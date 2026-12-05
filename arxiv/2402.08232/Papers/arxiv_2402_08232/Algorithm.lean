module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Integrating
   High-Dimensional Functions Deterministically", arXiv:2402.08232 (v1),
   https://arxiv.org/abs/2402.08232v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08232.Model
public import Papers.arxiv_2402_08232.CorrelationDecay
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-!
# Deterministic Correlation-Decay Algorithms for Marginals and Partition Functions

This module formalizes the recursive marginal probability estimator `approxProb` (Algorithm 1),
its geometric accuracy and complexity bounds, its uniform lower bound, and the sequential
partition-function estimator `approxZ` (Algorithm 2) with `O(1 / n)` relative error and
quasi-polynomial `N^{O(η log(N n))}` operation complexity (`arXiv:2402.08232v1`, Section 5).

## Main declarations

- `canonicalNbrEnum`, `approxProb`, `approxProb_zero`, `approxProb_succ`, `approxProb_nonneg`,
  `sum_approxProb_eq_one`, `isMarginalVec_approxProb`: canonical enumeration of unconstrained
  neighbors, recursive correlation-decay marginal estimator, and validity of its output and
  recursive subproblem distributions.
- `abs_approxProb_sub_marginalProb_le`, `approxProb_lower_bound`,
  `approxProb_lower_bound_of_isConnected`: `(1 - δ)^d` geometric decay of marginal approximation
  error and `1 / (√2 * N)` uniform lower bound on estimated marginals.
- `approxProbCalls`, `approxProbOps`, `approxProbCalls_le`, `approxProbCalls_le_two_mul_pow`,
  `approxProbCalls_isBigO`, `approxProbCalls_isBigO_pow`, `approxProbOps_le`,
  `approxProbOps_le_pow`, `approxProbOps_le_twelve_mul_pow`, `approxProbOps_isBigO`,
  `approxProbOps_isBigO_pow`: recursive call and elementary operation counts for `approxProb`
  together with explicit `O(N^{η d})` and pure `N`-power upper bounds.
- `approxZ`, `chosenDepth`, `rpow_chosenDepth_le`, `chosenDepth_le_mul_log_add`,
  `chosenDepth_isBigO_log`, `approxZ_div_partitionFun_pow_bounds`, `approxZ_relative_error`,
  `abs_approxZ_div_partitionFun_sub_one_le`, `approxZOps`, `approxZOps_le`,
  `approxZOps_chosenDepth_le_rpow`: partition-function estimator, logarithmic recursion depth
  schedule, `1 - 1 / n` to `1 + 2 / n` relative accuracy bounds, and `N^{O(η log(N n))}` runtime
  bound.

## Source correspondence

- Section 5 (`sections/algorithm_arxiv.tex`):
  - Algorithm `alg:prob`: `approxProb`.
  - Lemma `prob bound`: `abs_approxProb_sub_marginalProb_le`, `approxProbCalls_le_two_mul_pow`,
    `approxProbCalls_isBigO_pow`, `approxProbOps_le_twelve_mul_pow`, `approxProbOps_isBigO_pow`.
  - Lemma `g_m lower lemma` (applied to `approxProb`): `approxProb_lower_bound`,
    `approxProb_lower_bound_of_isConnected`.
  - Algorithm `alg:Z`: `approxZ`.
  - Theorem `final alg`: `chosenDepth`, `rpow_chosenDepth_le`, `chosenDepth_isBigO_log`,
    `approxZ_relative_error`, `abs_approxZ_div_partitionFun_sub_one_le`, `approxZOps`,
    `approxZOps_le`, `approxZOps_chosenDepth_le_rpow`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2402_08232

section ApproxProbAlgorithm

/-- Canonical equivalence enumerating the unconstrained neighbors of `v` in `H` under `β`. -/
noncomputable def canonicalNbrEnum {V : Type*} [Fintype V]
    (H : Hypergraph V) {N : ℕ} (v : V) (β : V → Option (Fin N)) :
    Fin (unconstrainedNeighbors H v β).card ≃ unconstrainedNeighbors H v β :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (unconstrainedNeighbors H v β))).symm

/-- Definitional unfolding of `canonicalNbrEnum`. -/
lemma canonicalNbrEnum_def {V : Type*} [Fintype V]
    (H : Hypergraph V) {N : ℕ} (v : V) (β : V → Option (Fin N)) :
    canonicalNbrEnum H v β =
      (Fintype.equivFinOfCardEq (Fintype.card_coe (unconstrainedNeighbors H v β))).symm := by
  rfl

/-- Recursive correlation-decay estimator approximating the single-vertex marginal probability at
`v` under partial constraints `β` at recursion depth `d`. -/
noncomputable def approxProb {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) : ℕ → Fin N → ℝ
  | 0, _ => 1 / (N : ℝ)
  | d + 1, m =>
      let vEnum := canonicalNbrEnum H v β
      recursionMap H Φ N v β vEnum m (fun ⟨j, barY⟩ =>
        approxProb (H.induce (V(H) \ {v})) Φ N (vEnum j).1
          (extendPrefix β vEnum barY) d (barY ⟨j.1, Nat.lt_succ_self j.1⟩))
termination_by d _ => d

/-- Base case `d = 0` of `approxProb`, returning the uniform distribution `1 / N`. -/
@[simp]
theorem approxProb_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) (m : Fin N) :
    approxProb H Φ N v β 0 m = 1 / (N : ℝ) := by
  rw [approxProb]

/-- Recursive step `d + 1` of `approxProb` via `recursionMap` on `H.induce (V(H) \ {v})`. -/
theorem approxProb_succ {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) (d : ℕ) (m : Fin N) :
    approxProb H Φ N v β (d + 1) m =
      recursionMap H Φ N v β (canonicalNbrEnum H v β) m (fun ⟨j, barY⟩ =>
        approxProb (H.induce (V(H) \ {v})) Φ N (canonicalNbrEnum H v β j).1
          (extendPrefix β (canonicalNbrEnum H v β) barY) d
          (barY ⟨j.1, Nat.lt_succ_self j.1⟩)) := by
  rw [approxProb]

private lemma mem_edgeFinset_of_induce {V : Type*} [Fintype V]
    {H : Hypergraph V} {X : Set V} {e : Finset V} (he : e ∈ edgeFinset (H.induce X)) :
    e ∈ edgeFinset H := by
  rw [mem_edgeFinset_iff, Hypergraph.mem_induce_edgeSet_iff] at he
  exact mem_edgeFinset_iff.mpr he.1

private lemma mem_edgeFinset_of_incEdgesFinset {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {v : V} {e : Finset V} (he : e ∈ incEdgesFinset H v) :
    e ∈ edgeFinset H :=
  mem_edgeFinset_iff.mpr (mem_incEdgesFinset_iff.mp he).1

private lemma extendPrefix_snoc_congr {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    {j : Fin η'} (pref : Fin j.1 → Fin N) (y z : Fin N) :
    extendPrefix β vEnum (Fin.snoc pref y) = extendPrefix β vEnum (Fin.snoc pref z) := by
  ext u
  by_cases hu : u ∈ S
  · let i := vEnum.symm ⟨u, hu⟩
    have hui : (vEnum i).1 = u := congrArg Subtype.val (vEnum.apply_symm_apply ⟨u, hu⟩)
    rw [← hui]
    by_cases hi : i.1 < j.1
    · rw [extendPrefix_apply_enum_lt β vEnum _ hi, extendPrefix_apply_enum_lt β vEnum _ hi]
      have hcast : (⟨i.1, Nat.lt_trans hi (Nat.lt_succ_self j.1)⟩ : Fin (j.1 + 1)) =
          (⟨i.1, hi⟩ : Fin j.1).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · have hle : j.1 ≤ i.1 := Nat.le_of_not_lt hi
      rw [extendPrefix_apply_enum_le β vEnum _ hle, extendPrefix_apply_enum_le β vEnum _ hle]
  · rw [extendPrefix_apply_notMem β vEnum _ hu, extendPrefix_apply_notMem β vEnum _ hu]

/-- Nonnegativity of `approxProb` under nonnegative edge potentials on `unitBox e`. -/
theorem approxProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) (d : ℕ) (m : Fin N) :
    0 ≤ approxProb H Φ N v β d m := by
  induction d generalizing H v β m with
  | zero =>
    rw [approxProb_zero]
    positivity
  | succ d ih =>
    rw [approxProb_succ]
    refine recursionMap_nonneg (fun e he => hΦ e (mem_edgeFinset_of_incEdgesFinset he))
      (NeZero.pos N) β (canonicalNbrEnum H v β) m fun ⟨j, barY⟩ => ?_
    exact ih (fun e he => hΦ e (mem_edgeFinset_of_induce he)) _ _ _

private lemma isMarginalVec_of_sum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) {d : ℕ}
    (hsum : ∀ {H' : Hypergraph V}, (∀ e ∈ edgeFinset H', ∀ z ∈ unitBox e, 0 < Φ e z) →
      ∀ (v' : V) (β' : V → Option (Fin N)), ∑ y : Fin N, approxProb H' Φ N v' β' d y = 1) :
    let vEnum := canonicalNbrEnum H v β
    IsMarginalVec (fun ⟨j, barY⟩ =>
      approxProb (H.induce (V(H) \ {v})) Φ N (vEnum j).1
        (extendPrefix β vEnum barY) d (barY ⟨j.1, Nat.lt_succ_self j.1⟩)) := by
  let vEnum := canonicalNbrEnum H v β
  let H' := H.induce (V(H) \ {v})
  have hΦ' : ∀ e ∈ edgeFinset H', ∀ z ∈ unitBox e, 0 < Φ e z :=
    fun e he => hΦ e (mem_edgeFinset_of_induce he)
  rw [isMarginalVec_iff]
  refine ⟨fun ⟨j, barY⟩ => approxProb_nonneg (fun e he z hz => (hΦ' e he z hz).le) N _ _ d _, ?_⟩
  intro j pref
  let β₀ := extendPrefix β vEnum (Fin.snoc pref 0)
  have hcongr : ∀ y : Fin N,
      approxProb H' Φ N (vEnum j).1
        (extendPrefix β vEnum (@Fin.snoc j.1 (fun _ => Fin N) pref y)) d
        ((@Fin.snoc j.1 (fun _ => Fin N) pref y) ⟨j.1, Nat.lt_succ_self j.1⟩) =
      approxProb H' Φ N (vEnum j).1 β₀ d y := by
    intro y
    have hlast : (@Fin.snoc j.1 (fun _ => Fin N) pref y) ⟨j.1, Nat.lt_succ_self j.1⟩ = y :=
      @Fin.snoc_last j.1 (fun _ => Fin N) y pref
    rw [hlast, extendPrefix_snoc_congr β vEnum pref y 0]
  rw [Finset.sum_congr rfl fun y _ => hcongr y]
  exact hsum hΦ' (vEnum j).1 β₀

/-- The estimated distribution `approxProb H Φ N v β d` sums to `1` over `Fin N` under positive
edge potentials. -/
theorem sum_approxProb_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) (d : ℕ) :
    ∑ m : Fin N, approxProb H Φ N v β d m = 1 := by
  induction d generalizing H v β with
  | zero =>
    simp [approxProb_zero, Finset.sum_const, nsmul_eq_mul]
  | succ d ih =>
    simp_rw [approxProb_succ]
    refine sum_recursionMap_eq_one (fun e he => hΦ e (mem_edgeFinset_of_incEdgesFinset he))
      (NeZero.pos N) β (canonicalNbrEnum H v β) ?_
    exact isMarginalVec_of_sum_eq_one hΦ N v β fun hΦ' v' β' => ih hΦ' v' β'

/-- The vector of recursive subproblem estimates computed at depth `d` inside `approxProb`
satisfies `IsMarginalVec` under positive edge potentials. -/
theorem isMarginalVec_approxProb {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] (v : V) (β : V → Option (Fin N)) (d : ℕ) :
    let vEnum := canonicalNbrEnum H v β
    IsMarginalVec (fun ⟨j, barY⟩ =>
      approxProb (H.induce (V(H) \ {v})) Φ N (vEnum j).1
        (extendPrefix β vEnum barY) d (barY ⟨j.1, Nat.lt_succ_self j.1⟩)) :=
  isMarginalVec_of_sum_eq_one hΦ N v β fun hΦ' v' β' => sum_approxProb_eq_one hΦ' N v' β' d

end ApproxProbAlgorithm

section ApproxProbBounds

private lemma pos_of_potentialBounds {V : Type*} [Fintype V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η) :
    ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z := by
  obtain ⟨hc, -, -, -, -, hΦ⟩ := potentialBounds_iff.mp hPot
  intro e he z hz
  have heE : (e : Set V) ∈ E(H) := mem_edgeFinset_iff.mp he
  exact (hc e heE).trans_le (hΦ e heE z hz).1

private lemma extendPrefix_isSome_mem_induce {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {N η' : ℕ} {v : V} {β : V → Option (Fin N)}
    (hvβ : β v = none) (hβ : ∀ u, (β u).isSome → u ∈ V(H))
    (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {j : Fin η'} (barY : Fin (j.1 + 1) → Fin N) :
    ∀ u, (extendPrefix β vEnum barY u).isSome → u ∈ V(H.induce (V(H) \ {v})) := by
  intro u hu
  rw [Hypergraph.induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases huS : u ∈ unconstrainedNeighbors H v β
  · rw [mem_unconstrainedNeighbors_iff] at huS
    have huV : u ∈ V(H) := H.neighborSet_subset_vertexSet v huS.1
    exact ⟨huV, huV, huS.1.1⟩
  · rw [extendPrefix_apply_notMem β vEnum barY huS] at hu
    refine ⟨hβ u hu, hβ u hu, ?_⟩
    rintro rfl
    rw [hvβ] at hu
    simp at hu

private lemma mem_induce_diff_of_mem_unconstrainedNeighbors {V : Type*} [Fintype V]
    {H : Hypergraph V} {N : ℕ} {v u : V} {β : V → Option (Fin N)}
    (hu : u ∈ unconstrainedNeighbors H v β) :
    u ∈ V(H.induce (V(H) \ {v})) := by
  rw [mem_unconstrainedNeighbors_iff] at hu
  have huV : u ∈ V(H) := H.neighborSet_subset_vertexSet v hu.1
  rw [Hypergraph.induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨huV, huV, hu.1.1⟩

/-- Geometric error bound `|approxProb - marginalProb| ≤ (1 - δ)^d` at recursion depth `d` under
multiplicative potential bounds `PotentialBounds H Φ c δ Δ η` with `1 ≤ η`. -/
theorem abs_approxProb_sub_marginalProb_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (N : ℕ) [NeZero N] {v : V} (hv : v ∈ V(H)) {β : V → Option (Fin N)}
    (hvβ : β v = none) (hβ : ∀ u, (β u).isSome → u ∈ V(H)) (d : ℕ) (m : Fin N) :
    |approxProb H Φ N v β d m - marginalProb H Φ N v m β| ≤ (1 - δ) ^ d := by
  induction d generalizing H v β m with
  | zero =>
    have hΦpos := pos_of_potentialBounds hPot
    have hΦnn : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 ≤ Φ e z :=
      fun e he z hz => (hΦpos e he z hz).le
    rw [approxProb_zero, pow_zero]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.one_le)
    have hap0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hap1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNpos.le
    have hmp0 : 0 ≤ marginalProb H Φ N v m β := marginalProb_nonneg hΦnn N v m β
    have hmp1 : marginalProb H Φ N v m β ≤ 1 := marginalProb_le_one hΦnn N m hvβ
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  | succ d ih =>
    have hΦpos := pos_of_potentialBounds hPot
    obtain ⟨-, -, hδ1, -, -, -⟩ := potentialBounds_iff.mp hPot
    rw [approxProb_succ,
      marginalProb_eq_recursionMap H Φ hΦpos N hv hvβ hβ (canonicalNbrEnum H v β) m]
    have hxExact := isMarginalVec_induce_marginals hΦpos N hvβ hβ (canonicalNbrEnum H v β)
    have hxApprox := isMarginalVec_approxProb hΦpos N v β d
    have hlip := abs_recursionMap_sub_le hv hPot hη (NeZero.pos N) β
      (canonicalNbrEnum H v β) hxExact hxApprox m
    refine hlip.trans ?_
    rw [pow_succ' (1 - δ) d]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hδ1.le)
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (sub_nonneg.mpr hδ1.le) d)).mpr fun ⟨j, barY⟩ =>
      ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hPot' : PotentialBounds (H.induce (V(H) \ {v})) Φ c δ Δ η :=
      hPot.induce V(H).toFinite (V(H) \ {v})
    have hv' : (canonicalNbrEnum H v β j).1 ∈ V(H.induce (V(H) \ {v})) :=
      mem_induce_diff_of_mem_unconstrainedNeighbors (canonicalNbrEnum H v β j).2
    have hvβ' : extendPrefix β (canonicalNbrEnum H v β) barY (canonicalNbrEnum H v β j).1 = none :=
      (extendPrefix_apply_enum_le β (canonicalNbrEnum H v β) barY le_rfl).trans
        (mem_unconstrainedNeighbors_iff.mp (canonicalNbrEnum H v β j).2).2
    have hβ' := extendPrefix_isSome_mem_induce hvβ hβ (canonicalNbrEnum H v β) barY
    exact ih hPot' hv' hvβ' hβ' (barY ⟨j.1, Nat.lt_succ_self j.1⟩)

/-- Uniform positive lower bound `1 / (√2 * N) ≤ approxProb H Φ N v β d m` under multiplicative
potential bounds with `1 ≤ η`. -/
theorem approxProb_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) (N : ℕ) [NeZero N] (β : V → Option (Fin N)) (d : ℕ) (m : Fin N) :
    1 / (Real.sqrt 2 * (N : ℝ)) ≤ approxProb H Φ N v β d m := by
  cases d with
  | zero =>
    rw [approxProb_zero]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact one_div_le_one_div_of_le hNpos (by nlinarith)
  | succ d =>
    rw [approxProb_succ]
    exact recursionMap_lower_bound hv hPot hη (NeZero.pos N) β (canonicalNbrEnum H v β)
      (isMarginalVec_approxProb (pos_of_potentialBounds hPot) N v β d) m

/-- Uniform positive lower bound `1 / (√2 * N) ≤ approxProb H Φ N v β d m` on any connected
hypergraph `H` under multiplicative potential bounds. -/
theorem approxProb_lower_bound_of_isConnected {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hconn : H.IsConnected) (N : ℕ) [NeZero N] (β : V → Option (Fin N)) (d : ℕ) (m : Fin N) :
    1 / (Real.sqrt 2 * (N : ℝ)) ≤ approxProb H Φ N v β d m := by
  cases d with
  | zero =>
    rw [approxProb_zero]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact one_div_le_one_div_of_le hNpos (by nlinarith)
  | succ d =>
    rw [approxProb_succ]
    exact recursionMap_lower_bound_of_isConnected hv hPot hconn (NeZero.pos N) β
      (canonicalNbrEnum H v β) (isMarginalVec_approxProb (pos_of_potentialBounds hPot) N v β d) m

end ApproxProbBounds

section ApproxProbComplexity

/-- Total number of recursive `approxProb` invocations executed at recursion depth `d`. -/
noncomputable def approxProbCalls {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) (v : V) (β : V → Option (Fin N)) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
      let vEnum := canonicalNbrEnum H v β
      1 + ∑ p : PrefixIdx (unconstrainedNeighbors H v β).card N,
        approxProbCalls (H.induce (V(H) \ {v})) N (vEnum p.1).1
          (extendPrefix β vEnum p.2) d
termination_by d => d

/-- Base case `d = 0` of `approxProbCalls`. -/
@[simp]
theorem approxProbCalls_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) (v : V) (β : V → Option (Fin N)) :
    approxProbCalls H N v β 0 = 1 := by
  rw [approxProbCalls]

/-- Recursive step `d + 1` of `approxProbCalls`. -/
theorem approxProbCalls_succ {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) (v : V) (β : V → Option (Fin N)) (d : ℕ) :
    approxProbCalls H N v β (d + 1) =
      1 + ∑ p : PrefixIdx (unconstrainedNeighbors H v β).card N,
        approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
          (extendPrefix β (canonicalNbrEnum H v β) p.2) d := by
  rw [approxProbCalls]

/-- Total elementary operations performed by `approxProb` at recursion depth `d`, charging local
evaluation of `recursionMap`, constraint extension updates, and recursive subproblem calls. -/
noncomputable def approxProbOps {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) (v : V) (β : V → Option (Fin N)) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
      let η' := (unconstrainedNeighbors H v β).card
      let vEnum := canonicalNbrEnum H v β
      (1 + η') * (N ^ (η' + 1) + 1) +
        ∑ p : PrefixIdx η' N,
          ((1 + η') + approxProbOps (H.induce (V(H) \ {v})) N (vEnum p.1).1
            (extendPrefix β vEnum p.2) d)
termination_by d => d

/-- Base case `d = 0` of `approxProbOps`. -/
@[simp]
theorem approxProbOps_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) (v : V) (β : V → Option (Fin N)) :
    approxProbOps H N v β 0 = 1 := by
  rw [approxProbOps]

/-- Recursive step `d + 1` of `approxProbOps`. -/
theorem approxProbOps_succ {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) (v : V) (β : V → Option (Fin N)) (d : ℕ) :
    approxProbOps H N v β (d + 1) =
      let η' := (unconstrainedNeighbors H v β).card
      let vEnum := canonicalNbrEnum H v β
      (1 + η') * (N ^ (η' + 1) + 1) +
        ∑ p : PrefixIdx η' N,
          ((1 + η') + approxProbOps (H.induce (V(H) \ {v})) N (vEnum p.1).1
            (extendPrefix β vEnum p.2) d) := by
  rw [approxProbOps]

private lemma card_prefixIdx (η' N : ℕ) :
    Fintype.card (PrefixIdx η' N) = ∑ j : Fin η', N ^ (j.1 + 1) := by
  rw [Fintype.card_sigma]
  simp [Fintype.card_fin]

private lemma one_add_sum_pow_succ_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    1 + ∑ j : Fin m, N ^ (j.1 + 1) ≤ 2 * N ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc 1 + ((∑ j : Fin m, N ^ (j.1 + 1)) + N ^ (m + 1))
        = (1 + ∑ j : Fin m, N ^ (j.1 + 1)) + N ^ (m + 1) := by omega
      _ ≤ 2 * N ^ m + N ^ (m + 1) := Nat.add_le_add_right ih _
      _ ≤ N * N ^ m + N ^ (m + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (N ^ m) hN) _
      _ = 2 * N ^ (m + 1) := by rw [← pow_succ']; omega

private lemma card_unconstrainedNeighbors_le_eta {V : Type*} [Fintype V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (β : V → Option (Fin N)) :
    (unconstrainedNeighbors H v β).card ≤ η := by
  obtain ⟨-, -, -, -, hηb, -⟩ := potentialBounds_iff.mp hPot
  have hsub : ((unconstrainedNeighbors H v β : Finset V) : Set V) ⊆ H.neighborSet v := by
    intro u hu
    rw [Finset.mem_coe, mem_unconstrainedNeighbors_iff] at hu
    exact hu.1
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hηb v hv)

/-- Upper bound `approxProbCalls H N v β d ≤ (2 * N ^ η) ^ d` on the number of recursive calls
made by `approxProb` for `2 ≤ N`. -/
theorem approxProbCalls_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) (d : ℕ) :
    approxProbCalls H N v β d ≤ (2 * N ^ η) ^ d := by
  induction d generalizing H v β with
  | zero => simp
  | succ d ih =>
    rw [approxProbCalls_succ]
    let η' := (unconstrainedNeighbors H v β).card
    have hη' : η' ≤ η := card_unconstrainedNeighbors_le_eta hv hPot β
    have hPot' : PotentialBounds (H.induce (V(H) \ {v})) Φ c δ Δ η :=
      hPot.induce V(H).toFinite (V(H) \ {v})
    have hrec : ∀ p : PrefixIdx η' N,
        approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
          (extendPrefix β (canonicalNbrEnum H v β) p.2) d ≤ (2 * N ^ η) ^ d :=
      fun p => ih (mem_induce_diff_of_mem_unconstrainedNeighbors (canonicalNbrEnum H v β p.1).2)
        hPot' _
    have hB1 : 1 ≤ (2 * N ^ η) ^ d :=
      Nat.one_le_pow d _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    have hcard : 1 + Fintype.card (PrefixIdx η' N) ≤ 2 * N ^ η := by
      rw [card_prefixIdx]
      exact (one_add_sum_pow_succ_le hN η').trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hη'))
    calc 1 + ∑ p : PrefixIdx η' N,
            approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
              (extendPrefix β (canonicalNbrEnum H v β) p.2) d
        ≤ (2 * N ^ η) ^ d + ∑ _p : PrefixIdx η' N, (2 * N ^ η) ^ d :=
          Nat.add_le_add hB1 (Finset.sum_le_sum fun p _ => hrec p)
      _ = (1 + Fintype.card (PrefixIdx η' N)) * (2 * N ^ η) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      _ ≤ (2 * N ^ η) * (2 * N ^ η) ^ d := Nat.mul_le_mul_right _ hcard
      _ = (2 * N ^ η) ^ (d + 1) := (pow_succ' _ d).symm

/-- Asymptotic `O((2 * N ^ η) ^ d)` bound on `approxProbCalls` as `d → ∞` for `2 ≤ N`. -/
theorem approxProbCalls_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) :
    (fun d => (approxProbCalls H N v β d : ℝ)) =O[Filter.atTop]
      (fun d => (2 * (N : ℝ) ^ η) ^ d) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun d => ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast approxProbCalls_le hN hv hPot β d

/-- Upper bound `approxProbOps H N v β d ≤ (4 * (1 + η) * N ^ (η + 1)) ^ d` on the operation
count of `approxProb` for `2 ≤ N`. -/
theorem approxProbOps_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) (d : ℕ) :
    approxProbOps H N v β d ≤ (4 * (1 + η) * N ^ (η + 1)) ^ d := by
  let B := 4 * (1 + η) * N ^ (η + 1)
  induction d generalizing H v β with
  | zero => simp
  | succ d ih =>
    rw [approxProbOps_succ]
    let η' := (unconstrainedNeighbors H v β).card
    have hη' : η' ≤ η := card_unconstrainedNeighbors_le_eta hv hPot β
    have hPot' : PotentialBounds (H.induce (V(H) \ {v})) Φ c δ Δ η :=
      hPot.induce V(H).toFinite (V(H) \ {v})
    have hB1 : 1 ≤ B ^ d :=
      Nat.one_le_pow d B (by dsimp [B]; positivity)
    have hNpow1 : 1 ≤ N ^ (η + 1) := Nat.one_le_pow _ N (by omega)
    have hNpow_mono : N ^ (η' + 1) ≤ N ^ (η + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hloc : (1 + η') * (N ^ (η' + 1) + 1) ≤ 2 * (1 + η) * N ^ (η + 1) * B ^ d := by
      have h1 : (1 + η') * (N ^ (η' + 1) + 1) ≤ (1 + η) * (2 * N ^ (η + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      calc (1 + η') * (N ^ (η' + 1) + 1)
          ≤ 2 * (1 + η) * N ^ (η + 1) * 1 := by linarith
        _ ≤ 2 * (1 + η) * N ^ (η + 1) * B ^ d := Nat.mul_le_mul_left _ hB1
    have hcard : Fintype.card (PrefixIdx η' N) ≤ N ^ (η + 1) := by
      have hsum := one_add_sum_pow_succ_le hN η'
      rw [card_prefixIdx]
      calc ∑ j : Fin η', N ^ (j.1 + 1)
          ≤ 2 * N ^ η' := by omega
        _ ≤ 2 * N ^ η := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hη')
        _ ≤ N * N ^ η := Nat.mul_le_mul_right (N ^ η) hN
        _ = N ^ (η + 1) := (pow_succ' N η).symm
    have hrec : ∀ p : PrefixIdx η' N,
        approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
          (extendPrefix β (canonicalNbrEnum H v β) p.2) d ≤ B ^ d :=
      fun p => ih (mem_induce_diff_of_mem_unconstrainedNeighbors (canonicalNbrEnum H v β p.1).2)
        hPot' _
    have hsum_le :
        (∑ p : PrefixIdx η' N,
          ((1 + η') + approxProbOps (H.induce (V(H) \ {v})) N
            (canonicalNbrEnum H v β p.1).1 (extendPrefix β (canonicalNbrEnum H v β) p.2) d)) ≤
        2 * (1 + η) * N ^ (η + 1) * B ^ d := by
      rw [Finset.sum_add_distrib]
      have hupd : (∑ _p : PrefixIdx η' N, (1 + η')) ≤ (1 + η) * N ^ (η + 1) * B ^ d := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        calc Fintype.card (PrefixIdx η' N) * (1 + η')
            ≤ N ^ (η + 1) * (1 + η) := Nat.mul_le_mul hcard (by omega)
          _ = (1 + η) * N ^ (η + 1) * 1 := by ring
          _ ≤ (1 + η) * N ^ (η + 1) * B ^ d := Nat.mul_le_mul_left _ hB1
      have hcalls :
          (∑ p : PrefixIdx η' N,
            approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
              (extendPrefix β (canonicalNbrEnum H v β) p.2) d) ≤
          (1 + η) * N ^ (η + 1) * B ^ d := by
        calc ∑ p : PrefixIdx η' N, _
            ≤ ∑ _p : PrefixIdx η' N, B ^ d := Finset.sum_le_sum fun p _ => hrec p
          _ = Fintype.card (PrefixIdx η' N) * B ^ d := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ (1 + η) * N ^ (η + 1) * B ^ d := by
              refine Nat.mul_le_mul_right (B ^ d) ?_
              calc Fintype.card (PrefixIdx η' N)
                  ≤ 1 * N ^ (η + 1) := by simpa using hcard
                _ ≤ (1 + η) * N ^ (η + 1) := Nat.mul_le_mul_right _ (by omega)
      linarith
    calc (1 + η') * (N ^ (η' + 1) + 1) + ∑ p : PrefixIdx η' N, _
        ≤ 2 * (1 + η) * N ^ (η + 1) * B ^ d + 2 * (1 + η) * N ^ (η + 1) * B ^ d :=
          Nat.add_le_add hloc hsum_le
      _ = B * B ^ d := by dsimp [B]; ring
      _ = B ^ (d + 1) := (pow_succ' B d).symm

private lemma one_add_le_two_pow (m : ℕ) : 1 + m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [pow_succ]
    omega

/-- Pure `N`-power bound `approxProbOps H N v β d ≤ N ^ (5 * η * d)` for `2 ≤ N` and `1 ≤ η`. -/
theorem approxProbOps_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η) (β : V → Option (Fin N)) (d : ℕ) :
    approxProbOps H N v β d ≤ N ^ (5 * η * d) := by
  have hbase : 4 * (1 + η) * N ^ (η + 1) ≤ N ^ (5 * η) := by
    have h4 : 4 ≤ N ^ 2 := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
    have h1η : 1 + η ≤ N ^ η :=
      (one_add_le_two_pow η).trans (Nat.pow_le_pow_left hN η)
    calc 4 * (1 + η) * N ^ (η + 1)
        ≤ N ^ 2 * N ^ η * N ^ (η + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h1η)
      _ = N ^ (2 + η + (η + 1)) := by rw [← pow_add, ← pow_add]
      _ ≤ N ^ (5 * η) := Nat.pow_le_pow_right (by omega) (by omega)
  calc approxProbOps H N v β d
      ≤ (4 * (1 + η) * N ^ (η + 1)) ^ d := approxProbOps_le hN hv hPot β d
    _ ≤ (N ^ (5 * η)) ^ d := Nat.pow_le_pow_left hbase d
    _ = N ^ (5 * η * d) := (pow_mul N (5 * η) d).symm

/-- Asymptotic `O((4 * (1 + η) * N ^ (η + 1)) ^ d)` bound on `approxProbOps` as `d → ∞` for
`2 ≤ N`. -/
theorem approxProbOps_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) :
    (fun d => (approxProbOps H N v β d : ℝ)) =O[Filter.atTop]
      (fun d => (4 * (1 + (η : ℝ)) * (N : ℝ) ^ (η + 1)) ^ d) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun d => ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast approxProbOps_le hN hv hPot β d

private lemma card_unconstrainedNeighbors_le {V : Type*} [Fintype V]
    {H : Hypergraph V} {N m : ℕ} {v : V} (hvm : (H.neighborSet v).ncard ≤ m)
    (β : V → Option (Fin N)) :
    (unconstrainedNeighbors H v β).card ≤ m := by
  have hsub : ((unconstrainedNeighbors H v β : Finset V) : Set V) ⊆ H.neighborSet v := by
    intro u hu
    rw [Finset.mem_coe, mem_unconstrainedNeighbors_iff] at hu
    exact hu.1
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hvm

private lemma one_add_card_prefixIdx_le_pow {N η η' : ℕ} (hN : 2 ≤ N) (hη : 1 ≤ η)
    (hη' : η' ≤ η - 1) :
    1 + Fintype.card (PrefixIdx η' N) ≤ N ^ η := by
  rw [card_prefixIdx]
  calc 1 + ∑ j : Fin η', N ^ (j.1 + 1)
      ≤ 2 * N ^ η' := one_add_sum_pow_succ_le hN η'
    _ ≤ N * N ^ η' := Nat.mul_le_mul_right (N ^ η') hN
    _ = N ^ (η' + 1) := (pow_succ' N η').symm
    _ ≤ N ^ η := Nat.pow_le_pow_right (by omega) (by omega)

private lemma induce_diff_neighborSet_le {V : Type*} [Finite V]
    {H : Hypergraph V} {η : ℕ} (hη_all : ∀ w ∈ V(H), (H.neighborSet w).ncard ≤ η) (v : V) :
    ∀ w ∈ V(H.induce (V(H) \ {v})),
      ((H.induce (V(H) \ {v})).neighborSet w).ncard ≤ η := by
  intro w hw
  rw [Hypergraph.induce_vertexSet] at hw
  exact (ncard_neighborSet_induce_diff_singleton_le H w v V(H).toFinite).trans (hη_all w hw.1)

private lemma induce_diff_neighborSet_sub_one_le {V : Type*} [Fintype V]
    {H : Hypergraph V} {η N : ℕ} (hη_all : ∀ w ∈ V(H), (H.neighborSet w).ncard ≤ η)
    (v : V) (β : V → Option (Fin N))
    (p : PrefixIdx (unconstrainedNeighbors H v β).card N) :
    ((H.induce (V(H) \ {v})).neighborSet (canonicalNbrEnum H v β p.1).1).ncard ≤ η - 1 := by
  have hp_nbr : (canonicalNbrEnum H v β p.1).1 ∈ H.neighborSet v :=
    (mem_unconstrainedNeighbors_iff.mp (canonicalNbrEnum H v β p.1).2).1
  have hp_V : (canonicalNbrEnum H v β p.1).1 ∈ V(H) :=
    H.neighborSet_subset_vertexSet v hp_nbr
  have hlt := ncard_neighborSet_induce_diff_singleton_lt_of_mem H hp_nbr V(H).toFinite
  have hle := hη_all _ hp_V
  omega

private lemma approxProbCalls_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {η N : ℕ} (hN : 2 ≤ N) (hη : 1 ≤ η)
    (hη_all : ∀ w ∈ V(H), (H.neighborSet w).ncard ≤ η)
    {v : V} (hv_sub : (H.neighborSet v).ncard ≤ η - 1)
    (β : V → Option (Fin N)) (d : ℕ) :
    approxProbCalls H N v β d ≤ N ^ (η * d) := by
  induction d generalizing H v β with
  | zero => simp
  | succ d ih =>
    rw [approxProbCalls_succ]
    let η' := (unconstrainedNeighbors H v β).card
    have hη' : η' ≤ η - 1 := card_unconstrainedNeighbors_le hv_sub β
    have hcard : 1 + Fintype.card (PrefixIdx η' N) ≤ N ^ η :=
      one_add_card_prefixIdx_le_pow hN hη hη'
    have h1 : 1 ≤ N ^ (η * d) := Nat.one_le_pow _ N (by omega)
    have hrec : ∀ p : PrefixIdx η' N,
        approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
          (extendPrefix β (canonicalNbrEnum H v β) p.2) d ≤ N ^ (η * d) :=
      fun p => ih (induce_diff_neighborSet_le hη_all v)
        (induce_diff_neighborSet_sub_one_le hη_all v β p) _
    calc 1 + ∑ p : PrefixIdx η' N,
            approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
              (extendPrefix β (canonicalNbrEnum H v β) p.2) d
        ≤ N ^ (η * d) + ∑ _p : PrefixIdx η' N, N ^ (η * d) :=
          Nat.add_le_add h1 (Finset.sum_le_sum fun p _ => hrec p)
      _ = (1 + Fintype.card (PrefixIdx η' N)) * N ^ (η * d) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      _ ≤ N ^ η * N ^ (η * d) := Nat.mul_le_mul_right _ hcard
      _ = N ^ (η * (d + 1)) := by rw [← pow_add]; congr 1; ring

/-- Tight call-count bound `approxProbCalls H N v β d ≤ 2 * N ^ (η * d)` for `2 ≤ N`, exploiting
the strict decrease in neighbor count under vertex deletion (`H \ {v}`). -/
theorem approxProbCalls_le_two_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) (d : ℕ) :
    approxProbCalls H N v β d ≤ 2 * N ^ (η * d) := by
  obtain ⟨-, -, -, -, hη_all, -⟩ := potentialBounds_iff.mp hPot
  cases d with
  | zero => simp
  | succ d =>
    rw [approxProbCalls_succ]
    let η' := (unconstrainedNeighbors H v β).card
    have hη' : η' ≤ η := card_unconstrainedNeighbors_le (hη_all v hv) β
    rcases Nat.eq_zero_or_pos η with rfl | hη
    · have hempty : IsEmpty (PrefixIdx η' N) := ⟨fun p => by have := p.1.2; omega⟩
      have hzero : (∑ p : PrefixIdx η' N,
          approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
            (extendPrefix β (canonicalNbrEnum H v β) p.2) d) = 0 :=
        @Fintype.sum_empty _ _ _ _ hempty _
      change 1 + ∑ p : PrefixIdx η' N, _ ≤ 2 * N ^ (0 * (d + 1))
      rw [hzero]
      simp
    · have h1 : 1 ≤ N ^ (η * d) := Nat.one_le_pow _ N (by omega)
      have hcard : 1 + Fintype.card (PrefixIdx η' N) ≤ 2 * N ^ η := by
        rw [card_prefixIdx]
        exact (one_add_sum_pow_succ_le hN η').trans
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hη'))
      have hrec : ∀ p : PrefixIdx η' N,
          approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
            (extendPrefix β (canonicalNbrEnum H v β) p.2) d ≤ N ^ (η * d) :=
        fun p => approxProbCalls_sub_le hN hη (induce_diff_neighborSet_le hη_all v)
          (induce_diff_neighborSet_sub_one_le hη_all v β p) _ d
      calc 1 + ∑ p : PrefixIdx η' N,
              approxProbCalls (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
                (extendPrefix β (canonicalNbrEnum H v β) p.2) d
          ≤ N ^ (η * d) + ∑ _p : PrefixIdx η' N, N ^ (η * d) :=
            Nat.add_le_add h1 (Finset.sum_le_sum fun p _ => hrec p)
        _ = (1 + Fintype.card (PrefixIdx η' N)) * N ^ (η * d) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
        _ ≤ (2 * N ^ η) * N ^ (η * d) := Nat.mul_le_mul_right _ hcard
        _ = 2 * (N ^ η * N ^ (η * d)) := by ring
        _ = 2 * N ^ (η * (d + 1)) := by rw [← pow_add]; congr 2; ring

/-- Asymptotic `O(N ^ (η * d))` call-count bound for `approxProb` as `d → ∞` when `2 ≤ N`. -/
theorem approxProbCalls_isBigO_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) :
    (fun d => (approxProbCalls H N v β d : ℝ)) =O[Filter.atTop]
      (fun d => (N : ℝ) ^ (η * d)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun d => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast approxProbCalls_le_two_mul_pow hN hv hPot β d

private lemma approxProbOps_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {η N : ℕ} (hN : 2 ≤ N) (hη : 1 ≤ η)
    (hη_all : ∀ w ∈ V(H), (H.neighborSet w).ncard ≤ η)
    {v : V} (hv_sub : (H.neighborSet v).ncard ≤ η - 1)
    (β : V → Option (Fin N)) (d : ℕ) :
    approxProbOps H N v β d ≤ 3 * η * N ^ (η * d) := by
  induction d generalizing H v β with
  | zero =>
    rw [approxProbOps_zero]
    simp only [Nat.mul_zero, pow_zero, mul_one]
    omega
  | succ d ih =>
    rw [approxProbOps_succ]
    let η' := (unconstrainedNeighbors H v β).card
    have hη' : η' ≤ η - 1 := card_unconstrainedNeighbors_le hv_sub β
    have hcard1 : 1 + Fintype.card (PrefixIdx η' N) ≤ N ^ η :=
      one_add_card_prefixIdx_le_pow hN hη hη'
    have hNpow_le : N ^ (η' + 1) ≤ N ^ η := Nat.pow_le_pow_right (by omega) (by omega)
    have hloc_upd :
        (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η') ≤
          2 * η * N ^ η := by
      have h1 : 1 + η' ≤ η := by omega
      have h2 : (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) ≤ 2 * N ^ η := by omega
      calc (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η')
          = (1 + η') * ((N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N)) := by ring
        _ ≤ η * (2 * N ^ η) := Nat.mul_le_mul h1 h2
        _ = 2 * η * N ^ η := by ring
    dsimp only
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_assoc]
    cases d with
    | zero =>
      simp only [approxProbOps_zero, Finset.sum_const, Finset.card_univ, smul_eq_mul, zero_add,
        mul_one]
      have hcard_le : Fintype.card (PrefixIdx η' N) ≤ N ^ η := by omega
      calc (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η') +
              Fintype.card (PrefixIdx η' N)
          ≤ 2 * η * N ^ η + N ^ η := Nat.add_le_add hloc_upd hcard_le
        _ = (2 * η + 1) * N ^ η := by ring
        _ ≤ (3 * η) * N ^ η := Nat.mul_le_mul_right _ (by omega)
    | succ r =>
      have hrec : ∀ p : PrefixIdx η' N,
          approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
            (extendPrefix β (canonicalNbrEnum H v β) p.2) (r + 1) ≤
          3 * η * N ^ (η * (r + 1)) :=
        fun p => ih (induce_diff_neighborSet_le hη_all v)
          (induce_diff_neighborSet_sub_one_le hη_all v β p) _
      have hpow_mono : N ^ η ≤ N ^ (η * (r + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      have hloc_le : 2 * η * N ^ η ≤ 3 * η * N ^ (η * (r + 1)) :=
        (Nat.mul_le_mul_right _ (by omega : 2 * η ≤ 3 * η)).trans
          (Nat.mul_le_mul_left _ hpow_mono)
      have hsum_rec :
          (∑ p : PrefixIdx η' N,
            approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
              (extendPrefix β (canonicalNbrEnum H v β) p.2) (r + 1)) ≤
          Fintype.card (PrefixIdx η' N) * (3 * η * N ^ (η * (r + 1))) := by
        calc ∑ p : PrefixIdx η' N, _
            ≤ ∑ _p : PrefixIdx η' N, 3 * η * N ^ (η * (r + 1)) :=
              Finset.sum_le_sum fun p _ => hrec p
          _ = Fintype.card (PrefixIdx η' N) * (3 * η * N ^ (η * (r + 1))) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      calc (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η') +
              ∑ p : PrefixIdx η' N, _
          ≤ 3 * η * N ^ (η * (r + 1)) +
              Fintype.card (PrefixIdx η' N) * (3 * η * N ^ (η * (r + 1))) :=
            Nat.add_le_add (hloc_upd.trans hloc_le) hsum_rec
        _ = (1 + Fintype.card (PrefixIdx η' N)) * (3 * η * N ^ (η * (r + 1))) := by ring
        _ ≤ N ^ η * (3 * η * N ^ (η * (r + 1))) := Nat.mul_le_mul_right _ hcard1
        _ = 3 * η * (N ^ η * N ^ (η * (r + 1))) := by ring
        _ = 3 * η * N ^ (η * (r + 1 + 1)) := by rw [← pow_add]; congr 2; ring

/-- Tight operation bound `approxProbOps H N v β d ≤ 12 * η * N ^ (η * d)` for `2 ≤ N`, `1 ≤ η`,
and `2 ≤ d`. -/
theorem approxProbOps_le_twelve_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η) (β : V → Option (Fin N))
    {d : ℕ} (hd : 2 ≤ d) :
    approxProbOps H N v β d ≤ 12 * η * N ^ (η * d) := by
  obtain ⟨-, -, -, -, hη_all, -⟩ := potentialBounds_iff.mp hPot
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
  rw [show r + 2 = (r + 1) + 1 from rfl, approxProbOps_succ]
  let η' := (unconstrainedNeighbors H v β).card
  have hη' : η' ≤ η := card_unconstrainedNeighbors_le (hη_all v hv) β
  have hNpow1 : 1 ≤ N ^ (η + 1) := Nat.one_le_pow _ N (by omega)
  have hNpow_mono : N ^ (η' + 1) ≤ N ^ (η + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcard : Fintype.card (PrefixIdx η' N) ≤ 2 * N ^ η := by
    have hsum := one_add_sum_pow_succ_le hN η'
    rw [card_prefixIdx]
    calc ∑ j : Fin η', N ^ (j.1 + 1)
        ≤ 2 * N ^ η' := by omega
      _ ≤ 2 * N ^ η := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hη')
  have h2Nη_le : 2 * N ^ η ≤ N ^ (η + 1) := by
    calc 2 * N ^ η ≤ N * N ^ η := Nat.mul_le_mul_right (N ^ η) hN
      _ = N ^ (η + 1) := (pow_succ' N η).symm
  have hpow_d : N ^ (η + 1) ≤ N ^ (η * (r + 2)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hroot_loc :
      (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η') ≤
        6 * η * N ^ (η * (r + 2)) := by
    have h1 : (1 + η') * (N ^ (η' + 1) + 1) ≤ (2 * η) * (2 * N ^ (η + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : Fintype.card (PrefixIdx η' N) * (1 + η') ≤ N ^ (η + 1) * (2 * η) :=
      Nat.mul_le_mul (hcard.trans h2Nη_le) (by omega)
    calc (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η')
        ≤ (2 * η) * (2 * N ^ (η + 1)) + N ^ (η + 1) * (2 * η) := Nat.add_le_add h1 h2
      _ = 6 * η * N ^ (η + 1) := by ring
      _ ≤ 6 * η * N ^ (η * (r + 2)) := Nat.mul_le_mul_left _ hpow_d
  have hrec : ∀ p : PrefixIdx η' N,
      approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
        (extendPrefix β (canonicalNbrEnum H v β) p.2) (r + 1) ≤
      3 * η * N ^ (η * (r + 1)) :=
    fun p => approxProbOps_sub_le hN hη (induce_diff_neighborSet_le hη_all v)
      (induce_diff_neighborSet_sub_one_le hη_all v β p) _ (r + 1)
  have hsum_rec :
      (∑ p : PrefixIdx η' N,
        approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
          (extendPrefix β (canonicalNbrEnum H v β) p.2) (r + 1)) ≤
      6 * η * N ^ (η * (r + 2)) := by
    calc ∑ p : PrefixIdx η' N, _
        ≤ ∑ _p : PrefixIdx η' N, 3 * η * N ^ (η * (r + 1)) := Finset.sum_le_sum fun p _ => hrec p
      _ = Fintype.card (PrefixIdx η' N) * (3 * η * N ^ (η * (r + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ (2 * N ^ η) * (3 * η * N ^ (η * (r + 1))) := Nat.mul_le_mul_right _ hcard
      _ = 6 * η * (N ^ η * N ^ (η * (r + 1))) := by ring
      _ = 6 * η * N ^ (η * (r + 2)) := by rw [← pow_add]; congr 2; ring
  dsimp only
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_assoc]
  calc (1 + η') * (N ^ (η' + 1) + 1) + Fintype.card (PrefixIdx η' N) * (1 + η') +
          ∑ p : PrefixIdx η' N, _
      ≤ 6 * η * N ^ (η * (r + 2)) + 6 * η * N ^ (η * (r + 2)) :=
        Nat.add_le_add hroot_loc hsum_rec
    _ = 12 * η * N ^ (η * (r + 2)) := by ring

/-- Asymptotic `O(N ^ (η * d))` operation-count bound for `approxProb` as `d → ∞` when `2 ≤ N`. -/
theorem approxProbOps_isBigO_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N : ℕ} (hN : 2 ≤ N) {v : V} (hv : v ∈ V(H))
    (hPot : PotentialBounds H Φ c δ Δ η) (β : V → Option (Fin N)) :
    (fun d => (approxProbOps H N v β d : ℝ)) =O[Filter.atTop]
      (fun d => (N : ℝ) ^ (η * d)) := by
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · refine Asymptotics.IsBigO.of_bound ((N : ℝ) + 1)
      (Filter.eventually_atTop.mpr ⟨1, fun d hd => ?_⟩)
    obtain ⟨-, -, -, -, hη_all, -⟩ := potentialBounds_iff.mp hPot
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
    let η' := (unconstrainedNeighbors H v β).card
    have hη'0 : η' = 0 := Nat.eq_zero_of_le_zero (card_unconstrainedNeighbors_le (hη_all v hv) β)
    have hempty : IsEmpty (PrefixIdx η' N) := ⟨fun p => by have := p.1.2; omega⟩
    have hops : approxProbOps H N v β (r + 1) = N + 1 := by
      rw [approxProbOps_succ]
      change (1 + η') * (N ^ (η' + 1) + 1) + ∑ p : PrefixIdx η' N, _ = N + 1
      have hzero : (∑ p : PrefixIdx η' N,
          ((1 + η') + approxProbOps (H.induce (V(H) \ {v})) N (canonicalNbrEnum H v β p.1).1
            (extendPrefix β (canonicalNbrEnum H v β) p.2) r)) = 0 :=
        @Fintype.sum_empty _ _ _ _ hempty _
      rw [hzero, hη'0]
      simp
    simp [hops, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
  · refine Asymptotics.IsBigO.of_bound (12 * (η : ℝ))
      (Filter.eventually_atTop.mpr ⟨2, fun d hd => ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hle := approxProbOps_le_twelve_mul_pow hN hv hPot hη β hd
    exact_mod_cast hle

end ApproxProbComplexity

section ApproxZAndFinalTheorem

/-- Deterministic partition-function estimator dividing `f(0)` by the product of sequential
`approxProb` estimates at value `0` along a vertex enumeration `vOrd : Fin n ≃ V(H)`. -/
noncomputable def approxZ {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {n : ℕ} (vOrd : Fin n ≃ V(H)) (d : ℕ) : ℝ :=
  hypergraphPotential H Φ (gridPoint N (fun _ => 0)) /
    ∏ i : Fin n, approxProb H Φ N (vOrd i).1 (prefixConstraints vOrd i.1) d 0

/-- Definitional unfolding of `approxZ`. -/
lemma approxZ_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {n : ℕ} (vOrd : Fin n ≃ V(H)) (d : ℕ) :
    approxZ H Φ N vOrd d =
      hypergraphPotential H Φ (gridPoint N (fun _ => 0)) /
        ∏ i : Fin n, approxProb H Φ N (vOrd i).1 (prefixConstraints vOrd i.1) d 0 := by
  rfl

/-- Logarithmic recursion depth `max 1 ⌈log(√2 * N * n^2) / (-log(1 - δ))⌉₊` achieving `1 / n^2`
per-vertex relative marginal error in `approxZ`. -/
noncomputable def chosenDepth (δ : ℝ) (N n : ℕ) : ℕ :=
  max 1 ⌈Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) / (-Real.log (1 - δ))⌉₊

/-- Definitional unfolding of `chosenDepth`. -/
lemma chosenDepth_def (δ : ℝ) (N n : ℕ) :
    chosenDepth δ N n =
      max 1 ⌈Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) / (-Real.log (1 - δ))⌉₊ := by
  rfl

/-- `chosenDepth δ N n` is always at least `1`. -/
theorem one_le_chosenDepth (δ : ℝ) (N n : ℕ) : 1 ≤ chosenDepth δ N n :=
  le_max_left _ _

/-- At depth `chosenDepth δ N n`, the decay factor `(1 - δ) ^ chosenDepth δ N n` is at most
`1 / (√2 * N * n^2)` whenever `0 < δ < 1`, `1 ≤ N`, and `1 ≤ n`. -/
theorem rpow_chosenDepth_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (1 - δ) ^ chosenDepth δ N n ≤ 1 / (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) := by
  let A : ℝ := Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hNn1 : (1 : ℝ) ≤ (N : ℝ) * (n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hN1 hn1
  have hA1 : 1 < A := by
    dsimp only [A]
    rw [mul_assoc]
    exact one_lt_mul_of_lt_of_le hsqrt hNn1
  have hApos : 0 < A := zero_lt_one.trans hA1
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ0
  have hneg_log_pos : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg h1δ_pos h1δ_lt)
  have hceil : Real.log A / (-Real.log (1 - δ)) ≤ (chosenDepth δ N n : ℝ) := by
    rw [chosenDepth_def]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hmul : Real.log A ≤ (chosenDepth δ N n : ℝ) * (-Real.log (1 - δ)) :=
    (div_le_iff₀ hneg_log_pos).mp hceil
  have hexp_le : (chosenDepth δ N n : ℝ) * Real.log (1 - δ) ≤ Real.log (1 / A) := by
    rw [one_div, Real.log_inv]
    linarith
  calc (1 - δ) ^ chosenDepth δ N n
      = (1 - δ) ^ (chosenDepth δ N n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = Real.exp (Real.log (1 - δ) * (chosenDepth δ N n : ℝ)) :=
        Real.rpow_def_of_pos h1δ_pos _
    _ = Real.exp ((chosenDepth δ N n : ℝ) * Real.log (1 - δ)) := by rw [mul_comm]
    _ ≤ Real.exp (Real.log (1 / A)) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / A := Real.exp_log (one_div_pos.mpr hApos)

/-- Explicit logarithmic upper bound on `chosenDepth δ N n` in terms of `log(N * n)`. -/
theorem chosenDepth_le_mul_log_add {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (chosenDepth δ N n : ℝ) ≤
      (2 / (-Real.log (1 - δ))) * Real.log ((N : ℝ) * n) +
        (1 + Real.log (Real.sqrt 2) / (-Real.log (1 - δ))) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ0
  have hden : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg h1δ_pos h1δ_lt)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have harg_ge1 : 1 ≤ Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsqrt_ge1 hN1) hn2_ge1
  let x : ℝ := Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) / (-Real.log (1 - δ))
  have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg harg_ge1) hden.le
  have hmax_le : (chosenDepth δ N n : ℝ) ≤ x + 1 := by
    rw [chosenDepth_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hx_nn).le
  have hlog_le :
      Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) ≤
        Real.log (Real.sqrt 2) + 2 * Real.log ((N : ℝ) * n) := by
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (Nat.cast_nonneg N) hN1
    have hNn_le : (N : ℝ) * (n : ℝ) ^ 2 ≤ ((N : ℝ) * n) ^ 2 := by
      calc (N : ℝ) * (n : ℝ) ^ 2
          ≤ (N : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hNN (sq_nonneg _)
        _ = ((N : ℝ) * n) ^ 2 := (mul_pow _ _ 2).symm
    have hprod_le : Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2 ≤
        Real.sqrt 2 * ((N : ℝ) * n) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hNn_le hsqrt_pos.le
    calc Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2)
        ≤ Real.log (Real.sqrt 2 * ((N : ℝ) * n) ^ 2) :=
          Real.log_le_log (by positivity) hprod_le
      _ = Real.log (Real.sqrt 2) + Real.log (((N : ℝ) * n) ^ 2) :=
          Real.log_mul hsqrt_pos.ne' (by positivity)
      _ = Real.log (Real.sqrt 2) + 2 * Real.log ((N : ℝ) * n) := by
          rw [Real.log_pow]; ring
  have hx_le : x ≤ Real.log (Real.sqrt 2) / (-Real.log (1 - δ)) +
      (2 / (-Real.log (1 - δ))) * Real.log ((N : ℝ) * n) := by
    dsimp [x]
    calc Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) / (-Real.log (1 - δ))
        ≤ (Real.log (Real.sqrt 2) + 2 * Real.log ((N : ℝ) * n)) / (-Real.log (1 - δ)) :=
          div_le_div_of_nonneg_right hlog_le hden.le
      _ = Real.log (Real.sqrt 2) / (-Real.log (1 - δ)) +
            (2 / (-Real.log (1 - δ))) * Real.log ((N : ℝ) * n) := by ring
  linarith

/-- For fixed `0 < δ < 1`, `chosenDepth δ m 1 = O(log m)` as `m → ∞`. -/
theorem chosenDepth_isBigO_log {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun m : ℕ => (chosenDepth δ m 1 : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => Real.log (m : ℝ)) := by
  let C₁ : ℝ := 2 / (-Real.log (1 - δ))
  let C₂ : ℝ := 1 + Real.log (Real.sqrt 2) / (-Real.log (1 - δ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (C₁ + C₂ / Real.log 2)
    (Filter.eventually_atTop.mpr ⟨2, fun m hm => ?_⟩)
  have hm1 : 1 ≤ m := by omega
  have hle : (chosenDepth δ m 1 : ℝ) ≤ C₁ * Real.log (m : ℝ) + C₂ := by
    simpa [C₁, C₂] using chosenDepth_le_mul_log_add hδ0 hδ1 hm1 le_rfl
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hC₂_nn : 0 ≤ C₂ := by
    have hden : 0 < -Real.log (1 - δ) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0))
    have hlog_nn : 0 ≤ Real.log (Real.sqrt 2) :=
      Real.log_nonneg (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    dsimp [C₂]
    positivity
  have hC₂_le : C₂ ≤ (C₂ / Real.log 2) * Real.log (m : ℝ) := by
    calc C₂ = (C₂ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ C₂ hlog2.ne').symm
      _ ≤ (C₂ / Real.log 2) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlogm (div_nonneg hC₂_nn hlog2.le)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hlog2.le.trans hlogm),
    add_mul]
  linarith

private lemma one_sub_mul_le_pow_sub {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have halg : 1 - ((k : ℝ) + 1) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      have hk : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
      have hring : (1 - (k : ℝ) * x) * (1 - x) = 1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by
        ring
      linarith
    exact halg.trans hmul

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Multiplicative `(1 ± 1 / n^2) ^ n` bounds on the ratio `approxZ / partitionFun` at recursion
depth `chosenDepth δ N n`. -/
theorem approxZ_div_partitionFun_pow_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (N : ℕ) [NeZero N] {n : ℕ} (hn : 2 ≤ n) (vOrd : Fin n ≃ V(H)) :
    (1 - 1 / (n : ℝ) ^ 2) ^ n ≤
        approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none) ∧
      approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none) ≤
        (1 + 1 / (n : ℝ) ^ 2) ^ n := by
  obtain ⟨-, hδ0, hδ1, -, -, -⟩ := potentialBounds_iff.mp hPot
  have hΦpos := pos_of_potentialBounds hPot
  let d := chosenDepth δ N n
  let xExact : Fin n → ℝ := fun i =>
    marginalProb H Φ N (vOrd i).1 0 (prefixConstraints vOrd i.1)
  let xApprox : Fin n → ℝ := fun i =>
    approxProb H Φ N (vOrd i).1 (prefixConstraints vOrd i.1) d 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h1n2_lt : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hn_pos)]
    calc (1 : ℝ) < 2 ^ 2 := by norm_num
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hn2 2
  have hstep : ∀ i : Fin n,
      0 < xApprox i ∧ 0 < xExact i ∧
        1 - 1 / (n : ℝ) ^ 2 ≤ xExact i / xApprox i ∧
        xExact i / xApprox i ≤ 1 + 1 / (n : ℝ) ^ 2 := by
    intro i
    have hvV : (vOrd i).1 ∈ V(H) := (vOrd i).2
    have hvβ : (prefixConstraints vOrd i.1 (vOrd i).1 : Option (Fin N)) = none :=
      prefixConstraints_apply_of_le vOrd le_rfl
    have hβ : ∀ u, (prefixConstraints vOrd i.1 u : Option (Fin N)).isSome → u ∈ V(H) := by
      intro u hu
      by_contra huV
      rw [prefixConstraints_apply_notMem vOrd i.1 huV] at hu
      simp at hu
    have hlo : 1 / (Real.sqrt 2 * (N : ℝ)) ≤ xApprox i :=
      approxProb_lower_bound hvV hPot hη N (prefixConstraints vOrd i.1) d 0
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hxA_pos : 0 < xApprox i := (one_div_pos.mpr (mul_pos hsqrt_pos hNpos)).trans_le hlo
    have herr : |xApprox i - xExact i| ≤ 1 / (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) :=
      (abs_approxProb_sub_marginalProb_le hPot hη N hvV hvβ hβ d 0).trans
        (rpow_chosenDepth_le hδ0 hδ1 NeZero.one_le (by omega))
    have herr' : |xExact i - xApprox i| ≤ xApprox i / (n : ℝ) ^ 2 := by
      rw [abs_sub_comm]
      refine herr.trans ?_
      calc 1 / (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2)
          = (1 / (Real.sqrt 2 * (N : ℝ))) / (n : ℝ) ^ 2 := by ring
        _ ≤ xApprox i / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlo (sq_nonneg _)
    have hrel : |xExact i / xApprox i - 1| ≤ 1 / (n : ℝ) ^ 2 := by
      have hdiv : xExact i / xApprox i - 1 = (xExact i - xApprox i) / xApprox i := by
        field_simp
      rw [hdiv, abs_div, abs_of_pos hxA_pos, div_le_iff₀ hxA_pos]
      calc |xExact i - xApprox i|
          ≤ xApprox i / (n : ℝ) ^ 2 := herr'
        _ = 1 / (n : ℝ) ^ 2 * xApprox i := by ring
    obtain ⟨hr1, hr2⟩ := abs_sub_le_iff.mp hrel
    have hge : 1 - 1 / (n : ℝ) ^ 2 ≤ xExact i / xApprox i := by linarith
    have hle : xExact i / xApprox i ≤ 1 + 1 / (n : ℝ) ^ 2 := by linarith
    have hxE_pos : 0 < xExact i := by
      have hq_pos : 0 < xExact i / xApprox i := (sub_pos.mpr h1n2_lt).trans_le hge
      exact (div_pos_iff_of_pos_right hxA_pos).mp hq_pos
    exact ⟨hxA_pos, hxE_pos, hge, hle⟩
  have hf0_pos : 0 < hypergraphPotential H Φ (gridPoint N (fun _ => 0)) :=
    hypergraphPotential_pos hΦpos fun v => gridPoint_mem_Icc N _ v (NeZero.pos N)
  have hprodA_ne : (∏ i : Fin n, xApprox i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hstep i).1.ne'
  have hprodE_ne : (∏ i : Fin n, xExact i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hstep i).2.1.ne'
  have hratio :
      approxZ H Φ N vOrd d / partitionFun H Φ N (fun _ => none) =
        ∏ i : Fin n, (xExact i / xApprox i) := by
    rw [approxZ_def, partitionFun_eq_zero_eval_mul_prod_inv H Φ hΦpos N vOrd]
    dsimp only [xApprox, xExact, d] at hprodA_ne hprodE_ne ⊢
    rw [Finset.prod_inv_distrib, Finset.prod_div_distrib]
    have hf0_ne := hf0_pos.ne'
    field_simp
  rw [hratio]
  refine ⟨?_, ?_⟩
  · calc (1 - 1 / (n : ℝ) ^ 2) ^ n
        = ∏ _i : Fin n, (1 - 1 / (n : ℝ) ^ 2) := by simp
      _ ≤ ∏ i : Fin n, (xExact i / xApprox i) :=
          prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => sub_nonneg.mpr h1n2_lt.le)
            (fun i _ => (hstep i).2.2.1)
  · calc ∏ i : Fin n, (xExact i / xApprox i)
        ≤ ∏ _i : Fin n, (1 + 1 / (n : ℝ) ^ 2) :=
          prod_le_prod_nonneg Finset.univ _ _
            (fun i _ => (sub_nonneg.mpr h1n2_lt.le).trans (hstep i).2.2.1)
            (fun i _ => (hstep i).2.2.2)
      _ = (1 + 1 / (n : ℝ) ^ 2) ^ n := by simp

/-- **Relative accuracy of `approxZ`**: for `2 ≤ n` and `1 ≤ η` under `PotentialBounds`,
`approxZ` at depth `chosenDepth δ N n` approximates `partitionFun` within `[1 - 1/n, 1 + 2/n]`. -/
theorem approxZ_relative_error {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (N : ℕ) [NeZero N] {n : ℕ} (hn : 2 ≤ n) (vOrd : Fin n ≃ V(H)) :
    1 - 1 / (n : ℝ) ≤
        approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none) ∧
      approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none) ≤
        1 + 2 / (n : ℝ) := by
  obtain ⟨hlo_pow, hhi_pow⟩ := approxZ_div_partitionFun_pow_bounds hPot hη N hn vOrd
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let x : ℝ := 1 / (n : ℝ) ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one (sq_pos_of_pos hn_pos)]
    calc (1 : ℝ) < 2 ^ 2 := by norm_num
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hn2 2
  have hnx : (n : ℝ) * x = 1 / (n : ℝ) := by
    dsimp [x]
    field_simp
  have hbern : 1 - 1 / (n : ℝ) ≤ (1 - x) ^ n := by
    have hb := one_sub_mul_le_pow_sub hx_lt1.le n
    rwa [hnx] at hb
  refine ⟨hbern.trans hlo_pow, hhi_pow.trans ?_⟩
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have h1px_le : 1 + x ≤ (1 - x)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1mx_pos]
    have hring : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
    linarith [sq_nonneg x]
  have h1mn_pos : 0 < 1 - 1 / (n : ℝ) := by
    have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hinv_le : (1 - 1 / (n : ℝ))⁻¹ ≤ 1 + 2 / (n : ℝ) := by
    rw [inv_eq_one_div, div_le_iff₀ h1mn_pos]
    have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have halg : (1 + 2 / (n : ℝ)) * (1 - 1 / (n : ℝ)) =
        1 + (1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) := by ring
    rw [halg]
    exact le_add_of_nonneg_right (mul_nonneg (one_div_nonneg.mpr hn_pos.le) (by linarith))
  calc (1 + x) ^ n
      ≤ ((1 - x)⁻¹) ^ n := pow_le_pow_left₀ (by linarith) h1px_le n
    _ = ((1 - x) ^ n)⁻¹ := inv_pow (1 - x) n
    _ ≤ (1 - 1 / (n : ℝ))⁻¹ := inv_anti₀ h1mn_pos hbern
    _ ≤ 1 + 2 / (n : ℝ) := hinv_le

/-- Symmetric relative error bound `|approxZ / partitionFun - 1| ≤ 2 / n` for `2 ≤ n`. -/
theorem abs_approxZ_div_partitionFun_sub_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (N : ℕ) [NeZero N] {n : ℕ} (hn : 2 ≤ n) (vOrd : Fin n ≃ V(H)) :
    |approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none) - 1| ≤
      2 / (n : ℝ) := by
  obtain ⟨hlo, hhi⟩ := approxZ_relative_error hPot hη N hn vOrd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h12 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Total elementary operations executed across the `n` sequential `approxProb` calls of `approxZ`
at recursion depth `d`. -/
noncomputable def approxZOps {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) {n : ℕ} (vOrd : Fin n ≃ V(H)) (d : ℕ) : ℕ :=
  ∑ i : Fin n, approxProbOps H N (vOrd i).1 (prefixConstraints vOrd i.1) d

/-- Definitional unfolding of `approxZOps`. -/
lemma approxZOps_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) {n : ℕ} (vOrd : Fin n ≃ V(H)) (d : ℕ) :
    approxZOps H N vOrd d =
      ∑ i : Fin n, approxProbOps H N (vOrd i).1 (prefixConstraints vOrd i.1) d := by
  rfl

/-- Combinatorial operation bound `approxZOps H N vOrd d ≤ n * N ^ (5 * η * d)` for `2 ≤ N` and
`1 ≤ η`. -/
theorem approxZOps_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N n : ℕ} (hN : 2 ≤ N) (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (vOrd : Fin n ≃ V(H)) (d : ℕ) :
    approxZOps H N vOrd d ≤ n * N ^ (5 * η * d) := by
  rw [approxZOps_def]
  calc ∑ i : Fin n, approxProbOps H N (vOrd i).1 (prefixConstraints vOrd i.1) d
      ≤ ∑ _i : Fin n, N ^ (5 * η * d) :=
        Finset.sum_le_sum fun i _ => approxProbOps_le_pow hN (vOrd i).2 hPot hη _ d
    _ = n * N ^ (5 * η * d) := by simp [Finset.sum_const, smul_eq_mul]

/-- Explicit `N^{O(η log(N n))}` operation complexity bound for `approxZ` at recursion depth
`chosenDepth δ N n` when `2 ≤ N`, `2 ≤ n`, and `1 ≤ η`. -/
theorem approxZOps_chosenDepth_le_rpow {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n)
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η) (vOrd : Fin n ≃ V(H)) :
    (approxZOps H N vOrd (chosenDepth δ N n) : ℝ) ≤
      (N : ℝ) ^ ((1 / Real.log 2 + 10 / (-Real.log (1 - δ)) + 5 / Real.log 4) *
        (η : ℝ) * Real.log ((N : ℝ) * n)) := by
  obtain ⟨-, hδ0, hδ1, -, -, -⟩ := potentialBounds_iff.mp hPot
  let L : ℝ := Real.log ((N : ℝ) * n)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hη1 : (1 : ℝ) ≤ η := Nat.one_le_cast.mpr hη
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h4_le : (4 : ℝ) ≤ (N : ℝ) * n := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (N : ℝ) * n := mul_le_mul hN2 hn2 (by norm_num) (by linarith)
  have hL_ge4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) h4_le
  have hL_pos : 0 < L := hlog4.trans_le hL_ge4
  have h1_le_L : 1 ≤ L / Real.log 4 := (one_le_div hlog4).mpr hL_ge4
  have hn_le_rpow : (n : ℝ) ≤ (N : ℝ) ^ ((1 / Real.log 2) * (η : ℝ) * L) := by
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
    have hexp1 : L ≤ Real.log (N : ℝ) * (L / Real.log 2) := by
      calc L = Real.log 2 * (L / Real.log 2) := (mul_div_cancel₀ L hlog2.ne').symm
        _ ≤ Real.log (N : ℝ) * (L / Real.log 2) :=
            mul_le_mul_of_nonneg_right hlogN (div_nonneg hL_pos.le hlog2.le)
    have hexp2 : L / Real.log 2 ≤ (1 / Real.log 2) * (η : ℝ) * L := by
      calc L / Real.log 2 = (1 / Real.log 2) * 1 * L := by ring
        _ ≤ (1 / Real.log 2) * (η : ℝ) * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hη1 (by positivity)) hL_pos.le
    have hexp : L ≤ Real.log (N : ℝ) * ((1 / Real.log 2) * (η : ℝ) * L) :=
      hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (hlog2.le.trans hlogN))
    calc (n : ℝ)
        ≤ (N : ℝ) * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hN1
      _ = Real.exp L := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log (N : ℝ) * ((1 / Real.log 2) * (η : ℝ) * L)) :=
          Real.exp_le_exp.mpr hexp
      _ = (N : ℝ) ^ ((1 / Real.log 2) * (η : ℝ) * L) :=
          (Real.rpow_def_of_pos (by linarith) _).symm
  have hd_le :
      (chosenDepth δ N n : ℝ) ≤ (2 / (-Real.log (1 - δ)) + 1 / Real.log 4) * L := by
    have hden : 0 < -Real.log (1 - δ) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0))
    have hsqrt2 : Real.sqrt 2 ≤ (N : ℝ) := by
      have hs2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact hs2.trans hN2
    have hsqrt_ge1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have harg_ge1 : 1 ≤ Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsqrt_ge1 hN1) hn2_ge1
    let x : ℝ := Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) / (-Real.log (1 - δ))
    have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg harg_ge1) hden.le
    have hmax : (chosenDepth δ N n : ℝ) ≤ x + 1 := by
      rw [chosenDepth_def, Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hx_nn).le
    have hnum_le : Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) ≤ 2 * L := by
      have hprod : Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2 ≤ ((N : ℝ) * n) ^ 2 := by
        have h1 : Real.sqrt 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hsqrt2 (Nat.cast_nonneg N)
        calc Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2
            ≤ (N : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = ((N : ℝ) * n) ^ 2 := (mul_pow _ _ 2).symm
      calc Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2)
          ≤ Real.log (((N : ℝ) * n) ^ 2) := Real.log_le_log (by positivity) hprod
        _ = 2 * L := by rw [Real.log_pow]; ring
    have hx_le : x ≤ (2 / (-Real.log (1 - δ))) * L := by
      dsimp [x]
      calc Real.log (Real.sqrt 2 * (N : ℝ) * (n : ℝ) ^ 2) / (-Real.log (1 - δ))
          ≤ (2 * L) / (-Real.log (1 - δ)) := div_le_div_of_nonneg_right hnum_le hden.le
        _ = (2 / (-Real.log (1 - δ))) * L := by ring
    calc (chosenDepth δ N n : ℝ)
        ≤ x + 1 := hmax
      _ ≤ (2 / (-Real.log (1 - δ))) * L + L / Real.log 4 := add_le_add hx_le h1_le_L
      _ = (2 / (-Real.log (1 - δ)) + 1 / Real.log 4) * L := by ring
  have hpow_le :
      ((N ^ (5 * η * chosenDepth δ N n) : ℕ) : ℝ) ≤
        (N : ℝ) ^ ((10 / (-Real.log (1 - δ)) + 5 / Real.log 4) * (η : ℝ) * L) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    push_cast
    calc 5 * (η : ℝ) * (chosenDepth δ N n : ℝ)
        ≤ 5 * (η : ℝ) * ((2 / (-Real.log (1 - δ)) + 1 / Real.log 4) * L) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = (10 / (-Real.log (1 - δ)) + 5 / Real.log 4) * (η : ℝ) * L := by ring
  have hcomb : (approxZOps H N vOrd (chosenDepth δ N n) : ℝ) ≤
      (n : ℝ) * ((N ^ (5 * η * chosenDepth δ N n) : ℕ) : ℝ) := by
    exact_mod_cast approxZOps_le hN hPot hη vOrd (chosenDepth δ N n)
  calc (approxZOps H N vOrd (chosenDepth δ N n) : ℝ)
      ≤ (n : ℝ) * ((N ^ (5 * η * chosenDepth δ N n) : ℕ) : ℝ) := hcomb
    _ ≤ (N : ℝ) ^ ((1 / Real.log 2) * (η : ℝ) * L) *
          (N : ℝ) ^ ((10 / (-Real.log (1 - δ)) + 5 / Real.log 4) * (η : ℝ) * L) :=
        mul_le_mul hn_le_rpow hpow_le (Nat.cast_nonneg _) (by positivity)
    _ = (N : ℝ) ^ ((1 / Real.log 2) * (η : ℝ) * L +
          (10 / (-Real.log (1 - δ)) + 5 / Real.log 4) * (η : ℝ) * L) :=
        (Real.rpow_add (by linarith : (0 : ℝ) < N) _ _).symm
    _ = (N : ℝ) ^ ((1 / Real.log 2 + 10 / (-Real.log (1 - δ)) + 5 / Real.log 4) *
          (η : ℝ) * L) := by congr 1; ring

end ApproxZAndFinalTheorem

end Papers.arxiv_2402_08232
