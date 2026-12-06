module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Aghajan, Miguel Jimenez-Aparicio,
   Michael E. Ropp, Jorge I. Poveda, "Distributed Priority-Based Load Shedding over Time-Varying
   Communication Networks", arXiv:2412.18033, https://arxiv.org/abs/2412.18033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Problem Formulation and Cumulative Criticality Functions (`arxiv-2412.18033`)

Lean 4 formalization (under standard Lean axioms) of Section II (`Problem Statement`, excluding
the persistent network connectivity condition Assumption 2) and Section III-A (`Cumulative
Criticality Functions`) of Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, and Jorge I.
Poveda, *Distributed Priority-Based Load Shedding over Time-Varying Communication Networks*
(`arXiv:2412.18033`).

## Main declarations

- **Priority-Based Load-Shedding Formulation (Section II-B–D)**:
  - `Papers.arxiv_2412_18033.IsDemandFeasible`: total load demand meets or exceeds the power loss
    `P`.
  - `Papers.arxiv_2412_18033.IsPriorityBased`, `Papers.arxiv_2412_18033.sublevelLoads`:
    priority-based load subsets and criticality sublevel sets.
  - `Papers.arxiv_2412_18033.IsOptimalLoadSet`, `Papers.arxiv_2412_18033.IsFeasiblePrioritySet`,
    `Papers.arxiv_2412_18033.IsOptimalPrioritySet`,
    `Papers.arxiv_2412_18033.isOptimalPrioritySet_iff_sub_le`,
    `Papers.arxiv_2412_18033.exists_isOptimalPrioritySet`: centralized load-shedding optimization
    formulations.
  - `Papers.arxiv_2412_18033.exists_monotone_equiv`, `Papers.arxiv_2412_18033.sortedPrefix`,
    `Papers.arxiv_2412_18033.exists_minimal_sortedPrefix`,
    `Papers.arxiv_2412_18033.isOptimalPrioritySet_sortedPrefix_of_injective`,
    `Papers.arxiv_2412_18033.exists_monotone_equiv_optimal_sortedPrefix`: sorted-prefix
    characterization.
  - `Papers.arxiv_2412_18033.regionLoads`, `Papers.arxiv_2412_18033.compositeCriticality`:
    regional partition of loads and composite criticality function.
- **Cumulative Criticality Functions and Optimal Thresholds (Section III-A)**:
  - `Papers.arxiv_2412_18033.unitStep`, `Papers.arxiv_2412_18033.ccf`,
    `Papers.arxiv_2412_18033.ccf_eq_sum_unitStep`,
    `continuousWithinAt_ccf_Ici`: cumulative criticality function and its right-continuity.
  - `Papers.arxiv_2412_18033.IsOptimalThreshold`,
    `Papers.arxiv_2412_18033.existsUnique_isOptimalThreshold`,
    `Papers.arxiv_2412_18033.obs_zstar`: optimal criticality threshold and criticality attainment.
  - `Papers.arxiv_2412_18033.isOptimalPrioritySet_sublevelLoads_of_injective`,
    `Papers.arxiv_2412_18033.tieSet`,
    `Papers.arxiv_2412_18033.ccf_sub_sum_le_of_isOptimalPrioritySet`: exactness under
    distinct criticalities, tie-set suboptimality bound, and Section III-A four-load tie
    example (`Papers.arxiv_2412_18033.sec3TieDemand`,
    `Papers.arxiv_2412_18033.sec3TieCrit`).
- **Lipschitz Surrogate CCF and Regional Decomposition (Section III-A)**:
  - `Papers.arxiv_2412_18033.IsCritGap`, `Papers.arxiv_2412_18033.minCritGap`,
    `Papers.arxiv_2412_18033.isCritGap_minCritGap`: positive criticality separation gap.
  - `Papers.arxiv_2412_18033.ramp`, `Papers.arxiv_2412_18033.surrogateCCF`,
    `Papers.arxiv_2412_18033.obs_fequalfhat`: piecewise-linear ramp, globally Lipschitz
    surrogate CCF, and exact agreement at load criticalities.
  - `Papers.arxiv_2412_18033.exists_surrogateCCF_eq`,
    `Papers.arxiv_2412_18033.mul_surrogateCCF_sub_nonneg`,
    `Papers.arxiv_2412_18033.existsUnique_surrogateCCF_eq`,
    `Papers.arxiv_2412_18033.counterexample_surrogateCCF_neg_root`: surrogate root existence,
    one-sided dissipativity, unique root existence when `P < ccf d C zStar`, and negative-root
    benchmark.
  - `Papers.arxiv_2412_18033.lem_approxZstar_gt`,
    `Papers.arxiv_2412_18033.lem_approxZstar_eq`,
    `Papers.arxiv_2412_18033.lem_approxZstar`,
    `Papers.arxiv_2412_18033.exists_pos_isolation_gap`,
    `Papers.arxiv_2412_18033.le_crit_iff_of_abs_sub_lt`: recovery of `zStar` from a surrogate
    root `zHat` and strict isolation gap around `zHat`.
  - `Papers.arxiv_2412_18033.regionalCCF`,
    `Papers.arxiv_2412_18033.regionalSurrogateCCF`,
    `Papers.arxiv_2412_18033.sum_regionalCCF`,
    `Papers.arxiv_2412_18033.sum_regionalSurrogateCCF`,
    `Papers.arxiv_2412_18033.regionalMinCrit`,
    `Papers.arxiv_2412_18033.inf_regionalMinCrit_eq_zStar`: regional CCFs, regional
    Lipschitz surrogate CCFs, and regional minimum criticality recovery.

## Source correspondence

- Assumption 1: `IsDemandFeasible`
- Definition 1: `IsPriorityBased`
- Equations (2)–(4):
  `IsOptimalLoadSet`, `IsOptimalPrioritySet`, `exists_minimal_sortedPrefix`,
  `isOptimalPrioritySet_sortedPrefix_of_injective`, `exists_monotone_equiv_optimal_sortedPrefix`
- Equation (5): `compositeCriticality`,
  `compositeCriticality_of_mem_regionLoads`
- Definition 2 & Equation (8): `ccf`, `ccf_eq_sum_unitStep`
- Equation (7): `IsOptimalThreshold`, `existsUnique_isOptimalThreshold`
- Lemma 1: `obs_zstar`
- Definition 3 & Equation (9): `IsCritGap`,
  `minCritGap`, `ramp`, `surrogateCCF`, `lipschitzWith_surrogateCCF`
- Lemma 2: `obs_fequalfhat`
- Lemma 3: `lem_approxZstar_gt`, `lem_approxZstar_eq`,
  `lem_approxZstar`, `counterexample_surrogateCCF_neg_root`
- Equation (11): `regionalMinCrit`, `inf_regionalMinCrit_eq_zStar`
- Equation (32): `exists_pos_isolation_gap`, `le_crit_iff_of_abs_sub_lt`

## Formalization Notes

Formalization notes on `arXiv:2412.18033`:
- Section III-A Lemma 3 (lines 408–411): when $0 \leq C(\ell) < c$,
  $\hat{f}(0) > 0$, so for $0 < \mathbb{P} < \hat{f}(0)$ the root $\hat{z}$ of
  $\hat{f}(\hat{z}) = \mathbb{P}$ is negative (`counterexample_surrogateCCF_neg_root`); Lemma 3 is
  formalized for general `zHat : ℝ`.
- Appendix proof of Lemma 1 (line 1094): $\min$ is a typographical slip for $\max$ over
  $\{C(\ell) \mid C(\ell) < \tilde{z}\}$ when nonempty; `obs_zstar` handles both cases.
-/

public section

namespace Papers.arxiv_2412_18033

/-! ### Section II-B–C: Load-Shedding Problem and Priority-Based Sets -/

section PrioritySets

variable {L : Type*}

/-- Priority-based load set: every selected load has criticality at most that of every unselected
load. -/
def IsPriorityBased (C : L → ℝ) (A : Finset L) : Prop :=
  ∀ ℓ ∈ A, ∀ ℓ' ∉ A, C ℓ ≤ C ℓ'

/-- Definitional unfolding of `IsPriorityBased`. -/
theorem isPriorityBased_def (C : L → ℝ) (A : Finset L) :
    IsPriorityBased C A ↔ ∀ ℓ ∈ A, ∀ ℓ' ∉ A, C ℓ ≤ C ℓ' := Iff.rfl

/-- The empty load set is priority-based for any criticality function. -/
@[simp]
theorem isPriorityBased_empty (C : L → ℝ) : IsPriorityBased C ∅ :=
  fun ℓ hℓ ↦ False.elim (Finset.notMem_empty ℓ hℓ)

/-- Centralized load-shedding optimality without criticality constraints: `A` meets the required
shedding `P` with minimum total shed demand. -/
def IsOptimalLoadSet (d : L → ℝ) (P : ℝ) (A : Finset L) : Prop :=
  P ≤ ∑ ℓ ∈ A, d ℓ ∧ ∀ A' : Finset L, P ≤ ∑ ℓ ∈ A', d ℓ → ∑ ℓ ∈ A, d ℓ ≤ ∑ ℓ ∈ A', d ℓ

/-- Definitional unfolding of `IsOptimalLoadSet`. -/
theorem isOptimalLoadSet_def (d : L → ℝ) (P : ℝ) (A : Finset L) :
    IsOptimalLoadSet d P A ↔
      P ≤ ∑ ℓ ∈ A, d ℓ ∧ ∀ A' : Finset L, P ≤ ∑ ℓ ∈ A', d ℓ → ∑ ℓ ∈ A, d ℓ ≤ ∑ ℓ ∈ A', d ℓ :=
  Iff.rfl

/-- Minimizing total shed demand `∑ ℓ ∈ A, d ℓ` is equivalent to minimizing excess shed demand
`(∑ ℓ ∈ A, d ℓ) - P`. -/
theorem isOptimalLoadSet_iff_sub_le (d : L → ℝ) (P : ℝ) (A : Finset L) :
    IsOptimalLoadSet d P A ↔
      P ≤ ∑ ℓ ∈ A, d ℓ ∧
        ∀ A' : Finset L, P ≤ ∑ ℓ ∈ A', d ℓ → (∑ ℓ ∈ A, d ℓ) - P ≤ (∑ ℓ ∈ A', d ℓ) - P := by
  simp only [IsOptimalLoadSet, sub_le_sub_iff_right]

/-- A subset of loads is a feasible priority-based shedding set if it is priority-based and its
total demand is at least `P`. -/
def IsFeasiblePrioritySet (d C : L → ℝ) (P : ℝ) (A : Finset L) : Prop :=
  IsPriorityBased C A ∧ P ≤ ∑ ℓ ∈ A, d ℓ

/-- Definitional unfolding of `IsFeasiblePrioritySet`. -/
theorem isFeasiblePrioritySet_def (d C : L → ℝ) (P : ℝ) (A : Finset L) :
    IsFeasiblePrioritySet d C P A ↔ IsPriorityBased C A ∧ P ≤ ∑ ℓ ∈ A, d ℓ := Iff.rfl

theorem isFeasiblePrioritySet_iff (d C : L → ℝ) (P : ℝ) (A : Finset L) :
    IsFeasiblePrioritySet d C P A ↔ IsPriorityBased C A ∧ P ≤ ∑ ℓ ∈ A, d ℓ := Iff.rfl

/-- Optimal priority-based load-shedding set: a feasible priority-based set minimizing total shed
power demand among all feasible priority-based sets. -/
def IsOptimalPrioritySet (d C : L → ℝ) (P : ℝ) (A : Finset L) : Prop :=
  IsFeasiblePrioritySet d C P A ∧
    ∀ A' : Finset L, IsFeasiblePrioritySet d C P A' → ∑ ℓ ∈ A, d ℓ ≤ ∑ ℓ ∈ A', d ℓ

/-- Definitional unfolding of `IsOptimalPrioritySet`. -/
theorem isOptimalPrioritySet_def (d C : L → ℝ) (P : ℝ) (A : Finset L) :
    IsOptimalPrioritySet d C P A ↔
      IsFeasiblePrioritySet d C P A ∧
        ∀ A' : Finset L, IsFeasiblePrioritySet d C P A' → ∑ ℓ ∈ A, d ℓ ≤ ∑ ℓ ∈ A', d ℓ := Iff.rfl

/-- Minimizing total shed demand over feasible priority-based sets is equivalent to minimizing the
excess shed demand `(∑ ℓ ∈ A, d ℓ) - P`. -/
theorem isOptimalPrioritySet_iff_sub_le (d C : L → ℝ) (P : ℝ) (A : Finset L) :
    IsOptimalPrioritySet d C P A ↔
      IsFeasiblePrioritySet d C P A ∧
        ∀ A' : Finset L, IsFeasiblePrioritySet d C P A' →
          (∑ ℓ ∈ A, d ℓ) - P ≤ (∑ ℓ ∈ A', d ℓ) - P := by
  simp only [IsOptimalPrioritySet, sub_le_sub_iff_right]

/-- Under uniform criticality across all loads, priority-based optimality reduces to unprioritized
load-shedding optimality. -/
theorem isOptimalPrioritySet_const_iff (d : L → ℝ) (c₀ P : ℝ) (A : Finset L) :
    IsOptimalPrioritySet d (fun _ ↦ c₀) P A ↔ IsOptimalLoadSet d P A := by
  have hprio : ∀ B : Finset L, IsPriorityBased (fun _ : L ↦ c₀) B := fun _ _ _ _ _ ↦ le_rfl
  simp only [IsOptimalPrioritySet, IsFeasiblePrioritySet, IsOptimalLoadSet, hprio, true_and]

end PrioritySets

section FiniteLoads

variable {L : Type*} [Fintype L]

/-- Demand feasibility condition: total system load demand is at least the power loss `P`. -/
def IsDemandFeasible (d : L → ℝ) (P : ℝ) : Prop := P ≤ ∑ ℓ, d ℓ

/-- Definitional unfolding of `IsDemandFeasible`. -/
theorem isDemandFeasible_def (d : L → ℝ) (P : ℝ) : IsDemandFeasible d P ↔ P ≤ ∑ ℓ, d ℓ := Iff.rfl

@[simp]
theorem isDemandFeasible_iff (d : L → ℝ) (P : ℝ) : IsDemandFeasible d P ↔ P ≤ ∑ ℓ, d ℓ := Iff.rfl

/-- The full load set `Finset.univ` is priority-based for any criticality function. -/
@[simp]
theorem isPriorityBased_univ (C : L → ℝ) : IsPriorityBased C Finset.univ :=
  fun _ _ ℓ' hℓ' ↦ False.elim (hℓ' (Finset.mem_univ ℓ'))

/-- Sublevel set of loads whose criticality is at most `z`. -/
@[expose] noncomputable def sublevelLoads (C : L → ℝ) (z : ℝ) : Finset L :=
  Finset.univ.filter (fun ℓ ↦ C ℓ ≤ z)

/-- Definitional unfolding of `sublevelLoads`. -/
theorem sublevelLoads_def (C : L → ℝ) (z : ℝ) :
    sublevelLoads C z = Finset.univ.filter (fun ℓ ↦ C ℓ ≤ z) := rfl

@[simp]
theorem mem_sublevelLoads (C : L → ℝ) (z : ℝ) (ℓ : L) :
    ℓ ∈ sublevelLoads C z ↔ C ℓ ≤ z := by simp [sublevelLoads]

/-- Criticality sublevel sets are monotone with respect to inclusion. -/
theorem monotone_sublevelLoads (C : L → ℝ) : Monotone (sublevelLoads C) := fun _ _ hz _ hℓ ↦
  (mem_sublevelLoads C _ _).mpr (((mem_sublevelLoads C _ _).mp hℓ).trans hz)

/-- Every criticality sublevel set is priority-based. -/
@[simp]
theorem isPriorityBased_sublevelLoads (C : L → ℝ) (z : ℝ) :
    IsPriorityBased C (sublevelLoads C z) := fun _ hℓ _ hℓ' ↦
  ((mem_sublevelLoads C z _).mp hℓ).trans (lt_of_not_ge ((mem_sublevelLoads C z _).not.mp hℓ')).le

/-- Under `IsDemandFeasible d P`, an optimal priority-based load-shedding set exists. -/
theorem exists_isOptimalPrioritySet {d : L → ℝ} (C : L → ℝ) {P : ℝ}
    (hfeas : IsDemandFeasible d P) :
    ∃ A : Finset L, IsOptimalPrioritySet d C P A := by
  classical
  let feas : Finset (Finset L) := Finset.univ.filter (IsFeasiblePrioritySet d C P)
  have huniv : Finset.univ ∈ feas :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPriorityBased_univ C, hfeas⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image feas (fun B ↦ ∑ ℓ ∈ B, d ℓ) ⟨Finset.univ, huniv⟩
  rw [Finset.mem_filter] at hA
  refine ⟨A, hA.2, fun A' hA' ↦ hmin A' ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'⟩

/-- Under `IsDemandFeasible d P`, an optimal unprioritized load-shedding set exists. -/
theorem exists_isOptimalLoadSet {d : L → ℝ} {P : ℝ} (hfeas : IsDemandFeasible d P) :
    ∃ A : Finset L, IsOptimalLoadSet d P A := by
  obtain ⟨A, hA⟩ := exists_isOptimalPrioritySet (fun _ : L ↦ (0 : ℝ)) hfeas
  exact ⟨A, (isOptimalPrioritySet_const_iff d 0 P A).mp hA⟩

/-- Every finite load set admits an enumeration ordered monotonically by criticality. -/
theorem exists_monotone_equiv (C : L → ℝ) :
    ∃ σ : Fin (Fintype.card L) ≃ L, Monotone (C ∘ σ) := by
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  refine ⟨(Tuple.sort (C ∘ e)).trans e, ?_⟩
  exact Tuple.monotone_sort (C ∘ e)

/-- Prefix of the first `k` loads under an enumeration `σ : Fin (Fintype.card L) ≃ L`. -/
@[expose] def sortedPrefix (σ : Fin (Fintype.card L) ≃ L) (k : ℕ) : Finset L :=
  (Finset.univ.filter (fun i : Fin (Fintype.card L) ↦ (i : ℕ) < k)).map σ.toEmbedding

/-- Definitional unfolding of `sortedPrefix`. -/
theorem sortedPrefix_def (σ : Fin (Fintype.card L) ≃ L) (k : ℕ) :
    sortedPrefix σ k =
      (Finset.univ.filter (fun i : Fin (Fintype.card L) ↦ (i : ℕ) < k)).map σ.toEmbedding := rfl

@[simp]
theorem mem_sortedPrefix (σ : Fin (Fintype.card L) ≃ L) (k : ℕ) (ℓ : L) :
    ℓ ∈ sortedPrefix σ k ↔ (σ.symm ℓ : ℕ) < k := by
  simp only [sortedPrefix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ by simpa using hi, fun h ↦ ⟨σ.symm ℓ, h, σ.apply_symm_apply ℓ⟩⟩

@[simp]
theorem sortedPrefix_zero (σ : Fin (Fintype.card L) ≃ L) : sortedPrefix σ 0 = ∅ := by ext ℓ; simp

@[simp]
theorem sortedPrefix_card (σ : Fin (Fintype.card L) ≃ L) :
    sortedPrefix σ (Fintype.card L) = Finset.univ := by ext ℓ; simp [(σ.symm ℓ).isLt]

/-- Total demand over `sortedPrefix σ k` equals the indexed sum over `Fin k`. -/
theorem sum_sortedPrefix (d : L → ℝ) (σ : Fin (Fintype.card L) ≃ L) {k : ℕ}
    (hk : k ≤ Fintype.card L) :
    ∑ ℓ ∈ sortedPrefix σ k, d ℓ = ∑ i : Fin k, d (σ (Fin.castLE hk i)) := by
  rw [sortedPrefix, Finset.sum_map]
  have hmap : (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) =
      Finset.univ.filter (fun i : Fin (Fintype.card L) ↦ (i : ℕ) < k) := by
    ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb,
      Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩⟩
  rw [← hmap, Finset.sum_map]; rfl

/-- Every prefix of a criticality-monotone enumeration is priority-based. -/
theorem isPriorityBased_sortedPrefix {C : L → ℝ} {σ : Fin (Fintype.card L) ≃ L}
    (hσ : Monotone (C ∘ σ)) (k : ℕ) :
    IsPriorityBased C (sortedPrefix σ k) := fun ℓ hℓ ℓ' hℓ' ↦ by
  rw [mem_sortedPrefix] at hℓ hℓ'
  simpa [Function.comp_apply] using hσ (Fin.le_def.mpr (hℓ.le.trans (not_lt.mp hℓ')))

/-- Sorted-prefix characterization: for any criticality-monotone enumeration `σ` and feasible total
demand, there exists a minimal prefix `k ≤ Fintype.card L` whose load sum is at least `P`, and
that prefix is a feasible priority-based set. -/
theorem exists_minimal_sortedPrefix {d C : L → ℝ} {P : ℝ}
    (hfeas : IsDemandFeasible d P) {σ : Fin (Fintype.card L) ≃ L} (hσ : Monotone (C ∘ σ)) :
    ∃ k : ℕ, ∃ hk : k ≤ Fintype.card L,
      IsFeasiblePrioritySet d C P (sortedPrefix σ k) ∧
        P ≤ ∑ i : Fin k, d (σ (Fin.castLE hk i)) ∧
        ∀ j : ℕ, (hj : j < k) → ∑ i : Fin j, d (σ (Fin.castLE (hj.le.trans hk) i)) < P := by
  classical
  have hex : ∃ k : ℕ, k ≤ Fintype.card L ∧ P ≤ ∑ ℓ ∈ sortedPrefix σ k, d ℓ :=
    ⟨Fintype.card L, le_rfl, by simpa [sortedPrefix_card] using hfeas⟩
  obtain ⟨hk, hsum⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hk, ⟨isPriorityBased_sortedPrefix hσ _, hsum⟩,
    sum_sortedPrefix d σ hk ▸ hsum, fun j hj ↦ ?_⟩
  rw [← sum_sortedPrefix d σ (hj.le.trans hk)]
  exact lt_of_not_ge fun hge ↦ Nat.find_min hex hj ⟨hj.le.trans hk, hge⟩

/-- When criticality values are distinct and demands are nonnegative, the minimal feasible sorted
prefix is an optimal priority-based set. -/
theorem isOptimalPrioritySet_sortedPrefix_of_injective {d C : L → ℝ} {P : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hC : Function.Injective C) {σ : Fin (Fintype.card L) ≃ L}
    (hσ : Monotone (C ∘ σ)) {k : ℕ} (hfeas_k : IsFeasiblePrioritySet d C P (sortedPrefix σ k))
    (hmin : ∀ j : ℕ, j < k → ∑ ℓ ∈ sortedPrefix σ j, d ℓ < P) :
    IsOptimalPrioritySet d C P (sortedPrefix σ k) := by
  refine ⟨hfeas_k, fun A' hA' ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ ↦ hd ℓ⟩
  by_contra hnot
  obtain ⟨ℓ₀, hℓ₀_in, hℓ₀_out⟩ := Finset.not_subset.mp hnot
  have hi₀ : (σ.symm ℓ₀ : ℕ) < k := (mem_sortedPrefix σ k ℓ₀).mp hℓ₀_in
  have hsub : A' ⊆ sortedPrefix σ (σ.symm ℓ₀ : ℕ) := fun ℓ hℓ ↦ by
    rw [mem_sortedPrefix]; by_contra hge
    have hge_crit : C ℓ₀ ≤ C ℓ := by
      simpa [Function.comp_apply] using hσ (Fin.le_def.mpr (not_lt.mp hge))
    exact hℓ₀_out (hC (le_antisymm (hA'.1 ℓ hℓ ℓ₀ hℓ₀_out) hge_crit) ▸ hℓ)
  linarith [hA'.2, hmin _ hi₀, Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ ↦ hd ℓ]

/-- Unconditional sorted-prefix optimality: for nonnegative load demands and feasible total demand,
there exist a criticality-monotone enumeration `σ : Fin (Fintype.card L) ≃ L` and a prefix length
`k ≤ Fintype.card L` such that `sortedPrefix σ k` is an optimal priority-based load-shedding set and
every shorter prefix has total demand strictly below `P`. -/
theorem exists_monotone_equiv_optimal_sortedPrefix {d C : L → ℝ} {P : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hfeas : IsDemandFeasible d P) :
    ∃ σ : Fin (Fintype.card L) ≃ L, Monotone (C ∘ σ) ∧
      ∃ k ≤ Fintype.card L, IsOptimalPrioritySet d C P (sortedPrefix σ k) ∧
        ∀ j < k, ∑ ℓ ∈ sortedPrefix σ j, d ℓ < P := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_isOptimalPrioritySet C hfeas
  let opts : Finset (Finset L) := Finset.univ.filter (IsOptimalPrioritySet d C P)
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image opts Finset.card
    ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, hA₀⟩⟩
  have hA : IsOptimalPrioritySet d C P A := (Finset.mem_filter.mp hA_mem).2
  obtain ⟨σ₁, hσ₁⟩ := exists_monotone_equiv (fun x : {ℓ : L // ℓ ∈ A} ↦ C x.1)
  obtain ⟨σ₂, hσ₂⟩ := exists_monotone_equiv (fun x : {ℓ : L // ℓ ∉ A} ↦ C x.1)
  have hsum_card :
      Fintype.card {ℓ : L // ℓ ∈ A} + Fintype.card {ℓ : L // ℓ ∉ A} = Fintype.card L := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ A))
  let eFin := finSumFinEquiv.trans (finCongr hsum_card)
  let σ : Fin (Fintype.card L) ≃ L :=
    eFin.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans (Equiv.sumCompl (· ∈ A)))
  have hσ_app : ∀ s, σ (eFin s) = Equiv.sumCompl (· ∈ A) (Equiv.sumCongr σ₁ σ₂ s) :=
    fun s ↦ by simp [σ]
  have hσ_mono : Monotone (C ∘ σ) := fun x y hxy ↦ by
    obtain ⟨u, rfl⟩ := eFin.surjective x; obtain ⟨v, rfl⟩ := eFin.surjective y
    simp only [Function.comp_apply, hσ_app]
    rcases u with i | j <;> rcases v with i' | j'
    · exact hσ₁ (Fin.le_def.mpr (by simpa [eFin] using Fin.le_def.mp hxy))
    · exact hA.1.1 (σ₁ i).1 (σ₁ i).2 (σ₂ j').1 (σ₂ j').2
    · exfalso; have hle : Fintype.card {ℓ : L // ℓ ∈ A} + (j : ℕ) ≤ (i' : ℕ) := by
        simpa [eFin] using Fin.le_def.mp hxy
      omega
    · exact hσ₂ (Fin.le_def.mpr (by
        have hle : Fintype.card {ℓ : L // ℓ ∈ A} + (j : ℕ) ≤
            Fintype.card {ℓ : L // ℓ ∈ A} + (j' : ℕ) := by simpa [eFin] using Fin.le_def.mp hxy
        omega))
  let k := Fintype.card {ℓ : L // ℓ ∈ A}
  have hk_le : k ≤ Fintype.card L := by omega
  have hpref : sortedPrefix σ k = A := by
    ext ℓ; rw [mem_sortedPrefix]
    by_cases hℓ : ℓ ∈ A
    · have hsymm : σ.symm ℓ = eFin (Sum.inl (σ₁.symm ⟨ℓ, hℓ⟩)) := σ.injective (by simp [hσ_app])
      simpa [hsymm, eFin, hℓ, k] using (σ₁.symm ⟨ℓ, hℓ⟩).isLt
    · have hsymm : σ.symm ℓ = eFin (Sum.inr (σ₂.symm ⟨ℓ, hℓ⟩)) := σ.injective (by simp [hσ_app])
      simp [hsymm, eFin, hℓ, k]
  refine ⟨σ, hσ_mono, k, hk_le, hpref ▸ hA, fun j hj ↦ ?_⟩
  by_contra hnot_lt
  have hsub : sortedPrefix σ j ⊆ A := hpref ▸ fun ℓ hℓ ↦
    (mem_sortedPrefix σ k ℓ).mpr (((mem_sortedPrefix σ j ℓ).mp hℓ).trans hj)
  have hB_opt : IsOptimalPrioritySet d C P (sortedPrefix σ j) :=
    ⟨⟨isPriorityBased_sortedPrefix hσ_mono j, not_lt.mp hnot_lt⟩, fun A' hA' ↦
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ ↦ hd ℓ).trans (hA.2 A' hA')⟩
  have hssub : sortedPrefix σ j ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
    let idx : Fin (Fintype.card L) := ⟨j, hj.trans_le hk_le⟩
    have hinA : σ idx ∈ A := by rw [← hpref, mem_sortedPrefix, σ.symm_apply_apply]; exact hj
    have hinj : σ idx ∈ sortedPrefix σ j := heq.symm ▸ hinA
    rw [mem_sortedPrefix, σ.symm_apply_apply] at hinj; exact Nat.lt_irrefl j hinj⟩
  exact (Finset.card_lt_card hssub).not_ge
    (hA_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_opt⟩))

end FiniteLoads

/-! ### Section II-D: Regional Partition and Composite Criticality -/

section RegionalPartition

/-- Composite criticality of load `ℓ` combining load-nature criticality `C_n ℓ` and regional
criticality `C_r (regOf ℓ)` through an aggregation map `F`. -/
@[expose] def compositeCriticality {L Reg : Type*} (F : ℝ → ℝ → ℝ) (C_n : L → ℝ) (C_r : Reg → ℝ)
    (regOf : L → Reg) (ℓ : L) : ℝ :=
  F (C_n ℓ) (C_r (regOf ℓ))

/-- Definitional unfolding of `compositeCriticality`. -/
theorem compositeCriticality_def {L Reg : Type*} (F : ℝ → ℝ → ℝ) (C_n : L → ℝ) (C_r : Reg → ℝ)
    (regOf : L → Reg) (ℓ : L) :
    compositeCriticality F C_n C_r regOf ℓ = F (C_n ℓ) (C_r (regOf ℓ)) :=
  rfl

@[simp]
theorem compositeCriticality_apply {L Reg : Type*} (F : ℝ → ℝ → ℝ) (C_n : L → ℝ) (C_r : Reg → ℝ)
    (regOf : L → Reg) (ℓ : L) :
    compositeCriticality F C_n C_r regOf ℓ = F (C_n ℓ) (C_r (regOf ℓ)) :=
  rfl

variable {L Reg : Type*} [Fintype L]

/-- Subset of loads assigned to region `j`. -/
@[expose] noncomputable def regionLoads (regOf : L → Reg) (j : Reg) : Finset L :=
  @Finset.filter L (fun ℓ ↦ regOf ℓ = j) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional characterization of `regionLoads`. -/
theorem regionLoads_def (regOf : L → Reg) (j : Reg) :
    ∀ ℓ : L, ℓ ∈ regionLoads regOf j ↔ regOf ℓ = j := fun ℓ ↦ by simp [regionLoads]

@[simp]
theorem mem_regionLoads (regOf : L → Reg) (j : Reg) (ℓ : L) :
    ℓ ∈ regionLoads regOf j ↔ regOf ℓ = j := by simp [regionLoads]

/-- Loads assigned to distinct regions are disjoint. -/
theorem disjoint_regionLoads (regOf : L → Reg) {j j' : Reg} (hne : j ≠ j') :
    Disjoint (regionLoads regOf j) (regionLoads regOf j') :=
  Finset.disjoint_left.mpr fun ℓ h₁ h₂ ↦
    hne (((mem_regionLoads regOf j ℓ).mp h₁).symm.trans ((mem_regionLoads regOf j' ℓ).mp h₂))

/-- The family `regionLoads regOf` is pairwise disjoint across all regions. -/
theorem pairwiseDisjoint_regionLoads (regOf : L → Reg) :
    (Set.univ : Set Reg).PairwiseDisjoint (regionLoads regOf) :=
  fun _ _ _ _ hne ↦ disjoint_regionLoads regOf hne

/-- Every load belongs to the regional load set of its assigned region. -/
theorem exists_mem_regionLoads (regOf : L → Reg) (ℓ : L) :
    ∃! j : Reg, ℓ ∈ regionLoads regOf j :=
  ⟨regOf ℓ, by simp, fun _ hj ↦ (mem_regionLoads regOf _ ℓ).mp hj |>.symm⟩

/-- For any load `ℓ` in region `j`, its composite criticality evaluates `C_r` at `j`. -/
theorem compositeCriticality_of_mem_regionLoads (F : ℝ → ℝ → ℝ) (C_n : L → ℝ) (C_r : Reg → ℝ)
    (regOf : L → Reg) {j : Reg} {ℓ : L} (hℓ : ℓ ∈ regionLoads regOf j) :
    compositeCriticality F C_n C_r regOf ℓ = F (C_n ℓ) (C_r j) := by
  rw [mem_regionLoads] at hℓ; simp [hℓ]

/-- Summing any additive quantity over all regions and their assigned loads recovers the sum over
all loads. -/
theorem sum_regionLoads [Fintype Reg] {M : Type*} [AddCommMonoid M] (regOf : L → Reg)
    (g : L → M) :
    ∑ j : Reg, ∑ ℓ ∈ regionLoads regOf j, g ℓ = ∑ ℓ : L, g ℓ := by
  classical
  have hcongr : ∀ j : Reg, regionLoads regOf j = Finset.univ.filter (fun ℓ ↦ regOf ℓ = j) :=
    fun j ↦ by ext ℓ; simp
  simp_rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (fun ℓ (_ : ℓ ∈ Finset.univ) ↦ Finset.mem_univ (regOf ℓ)) g

end RegionalPartition

/-! ### Section III-A: Unit Step, Cumulative Criticality Function, and Optimal Threshold -/

/-- Right-continuous Heaviside unit step function on `ℝ`, equal to `1` on `[0, ∞)` and `0` on
`(-∞, 0)`. -/
@[expose] noncomputable def unitStep (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

/-- Definitional unfolding of `unitStep`. -/
theorem unitStep_def (z : ℝ) : unitStep z = if 0 ≤ z then 1 else 0 := rfl

theorem unitStep_of_nonneg {z : ℝ} (hz : 0 ≤ z) : unitStep z = 1 := by simp [unitStep, hz]

theorem unitStep_of_neg {z : ℝ} (hz : z < 0) : unitStep z = 0 := by simp [unitStep, not_le.mpr hz]

@[simp]
theorem unitStep_zero : unitStep 0 = 1 := by simp [unitStep]

/-- `unitStep` takes nonnegative values everywhere. -/
theorem unitStep_nonneg (z : ℝ) : 0 ≤ unitStep z := by by_cases hz : 0 ≤ z <;> simp [unitStep, hz]

/-- `unitStep` is bounded above by `1`. -/
theorem unitStep_le_one (z : ℝ) : unitStep z ≤ 1 := by by_cases hz : 0 ≤ z <;> simp [unitStep, hz]

/-- `unitStep` is monotone on `ℝ`. -/
theorem monotone_unitStep : Monotone unitStep := fun z₁ z₂ hz ↦ by
  by_cases h₁ : 0 ≤ z₁
  · rw [unitStep_of_nonneg h₁, unitStep_of_nonneg (h₁.trans hz)]
  · rw [unitStep_of_neg (lt_of_not_ge h₁)]; exact unitStep_nonneg z₂

/-- `unitStep` is right-continuous at every point `z : ℝ`. -/
theorem continuousWithinAt_unitStep_Ici (z : ℝ) :
    ContinuousWithinAt unitStep (Set.Ici z) z := by
  by_cases hz : 0 ≤ z
  · have hcongr : Set.EqOn unitStep (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici z) :=
      fun w hw ↦ unitStep_of_nonneg (hz.trans hw)
    exact continuousWithinAt_const.congr hcongr (unitStep_of_nonneg hz)
  · have hlt : z < 0 := lt_of_not_ge hz
    have hnhds : Set.Iio (0 : ℝ) ∈ nhds z := Iio_mem_nhds hlt
    have hcongr : unitStep =ᶠ[nhds z] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hnhds fun w hw ↦ unitStep_of_neg hw
    exact (continuousAt_const.congr hcongr.symm).continuousWithinAt

private theorem sum_filter_le_eq_sum_unitStep {L : Type*} (s : Finset L) (d C : L → ℝ) (z : ℝ) :
    ∑ ℓ ∈ s.filter (fun ℓ ↦ C ℓ ≤ z), d ℓ = ∑ ℓ ∈ s, d ℓ * unitStep (z - C ℓ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases h : C ℓ ≤ z
  · simp [h, unitStep_of_nonneg (sub_nonneg.mpr h)]
  · simp [h, unitStep_of_neg (sub_neg.mpr (lt_of_not_ge h))]

section CCF

variable {L : Type*} [Fintype L]

/-- Cumulative criticality function (CCF): sum of demands of all loads with criticality at most
`z`. -/
@[expose] noncomputable def ccf (d C : L → ℝ) (z : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ C ℓ ≤ z), d ℓ

/-- Definitional unfolding of `ccf`. -/
theorem ccf_def (d C : L → ℝ) (z : ℝ) :
    ccf d C z = ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ C ℓ ≤ z), d ℓ := rfl

/-- `ccf` equals the demand sum over `sublevelLoads C z`. -/
theorem ccf_eq_sum_sublevelLoads (d C : L → ℝ) (z : ℝ) :
    ccf d C z = ∑ ℓ ∈ sublevelLoads C z, d ℓ := rfl

/-- Step-function representation of the cumulative criticality function. -/
theorem ccf_eq_sum_unitStep (d C : L → ℝ) (z : ℝ) :
    ccf d C z = ∑ ℓ, d ℓ * unitStep (z - C ℓ) :=
  sum_filter_le_eq_sum_unitStep Finset.univ d C z

/-- When demands are nonnegative, `ccf` is nonnegative. -/
theorem ccf_nonneg {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) (z : ℝ) : 0 ≤ ccf d C z :=
  Finset.sum_nonneg fun ℓ _ ↦ hd ℓ

/-- When demands are nonnegative, `ccf` is bounded above by total system demand. -/
theorem ccf_le_sum {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) (z : ℝ) :
    ccf d C z ≤ ∑ ℓ, d ℓ := Finset.sum_le_univ_sum_of_nonneg hd

/-- When demands are nonnegative, `ccf` is monotone. -/
theorem monotone_ccf {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) : Monotone (ccf d C) :=
  fun _ _ hz ↦ Finset.sum_le_sum_of_subset_of_nonneg (monotone_sublevelLoads C hz) fun ℓ _ _ ↦ hd ℓ

/-- Below all load criticalities, `ccf` vanishes. -/
theorem ccf_eq_zero_of_forall_lt (d C : L → ℝ) {z : ℝ} (hz : ∀ ℓ, z < C ℓ) : ccf d C z = 0 :=
  Finset.sum_eq_zero fun ℓ hℓ ↦ False.elim ((hz ℓ).not_ge (Finset.mem_filter.mp hℓ).2)

/-- Below the minimum load criticality, `ccf` vanishes. -/
theorem ccf_of_lt_min (d C : L → ℝ) (hne : (Finset.univ : Finset L).Nonempty) {z : ℝ}
    (hz : z < Finset.univ.inf' hne C) : ccf d C z = 0 :=
  ccf_eq_zero_of_forall_lt d C fun ℓ ↦ hz.trans_le (Finset.inf'_le C (Finset.mem_univ ℓ))

/-- Above all load criticalities, `ccf` equals total system demand. -/
theorem ccf_eq_sum_of_forall_le (d C : L → ℝ) {z : ℝ} (hz : ∀ ℓ, C ℓ ≤ z) :
    ccf d C z = ∑ ℓ, d ℓ := by
  rw [ccf, Finset.filter_true_of_mem fun ℓ _ ↦ hz ℓ]

/-- At or above the maximum load criticality, `ccf` equals total system demand. -/
theorem ccf_of_max_le (d C : L → ℝ) (hne : (Finset.univ : Finset L).Nonempty) {z : ℝ}
    (hz : Finset.univ.sup' hne C ≤ z) : ccf d C z = ∑ ℓ, d ℓ :=
  ccf_eq_sum_of_forall_le d C fun ℓ ↦ (Finset.le_sup' C (Finset.mem_univ ℓ)).trans hz

/-- The cumulative criticality function is right-continuous at every threshold `z : ℝ`. -/
theorem continuousWithinAt_ccf_Ici (d C : L → ℝ) (z : ℝ) :
    ContinuousWithinAt (ccf d C) (Set.Ici z) z := by
  let strictAbove := Finset.univ.filter (fun ℓ : L ↦ z < C ℓ)
  by_cases hne : strictAbove.Nonempty
  · let z₁ := strictAbove.inf' hne C
    have hz_lt : z < z₁ := (Finset.lt_inf'_iff hne).mpr fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
    have hmem : Set.Ico z z₁ ∈ nhdsWithin z (Set.Ici z) :=
      mem_nhdsWithin.mpr ⟨Set.Iio z₁, isOpen_Iio, hz_lt, fun w hw ↦ ⟨hw.2, hw.1⟩⟩
    have hev : ccf d C =ᶠ[nhdsWithin z (Set.Ici z)] fun _ ↦ ccf d C z := by
      refine Filter.eventuallyEq_of_mem hmem fun w hw ↦ ?_
      simp only [ccf_eq_sum_sublevelLoads]; congr 1; ext ℓ; simp only [mem_sublevelLoads]
      refine ⟨fun hle ↦ ?_, fun hle ↦ hle.trans hw.1⟩
      by_contra hnot
      have hin : ℓ ∈ strictAbove := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, lt_of_not_ge hnot⟩
      exact hw.2.not_ge ((Finset.inf'_le C hin).trans hle)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine continuousWithinAt_const.congr (fun w hw ↦ ?_) rfl
    simp only [ccf_eq_sum_sublevelLoads]; congr 1; ext ℓ; simp only [mem_sublevelLoads]
    refine ⟨fun _ ↦ ?_, fun hle ↦ hle.trans hw⟩
    by_contra hnot
    have hin : ℓ ∈ strictAbove := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, lt_of_not_ge hnot⟩
    rw [hne] at hin; exact Finset.notMem_empty ℓ hin

/-- Optimal criticality threshold `zStar`: the smallest threshold at which `ccf d C` reaches at
least `P`. -/
def IsOptimalThreshold (d C : L → ℝ) (P zStar : ℝ) : Prop :=
  P ≤ ccf d C zStar ∧ ∀ z < zStar, ccf d C z < P

/-- Definitional unfolding of `IsOptimalThreshold`. -/
theorem isOptimalThreshold_def (d C : L → ℝ) (P zStar : ℝ) :
    IsOptimalThreshold d C P zStar ↔ P ≤ ccf d C zStar ∧ ∀ z < zStar, ccf d C z < P := Iff.rfl

theorem isOptimalThreshold_iff (d C : L → ℝ) (P zStar : ℝ) :
    IsOptimalThreshold d C P zStar ↔ P ≤ ccf d C zStar ∧ ∀ z < zStar, ccf d C z < P := Iff.rfl

/-- Existence of an optimal threshold forces the load type `L` to be nonempty. -/
theorem IsOptimalThreshold.nonempty {d C : L → ℝ} {P zStar : ℝ}
    (hz : IsOptimalThreshold d C P zStar) : Nonempty L := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  have hzero : ∀ z : ℝ, ccf d C z = 0 := fun z ↦ by simp [ccf]
  linarith [show P ≤ 0 by simpa [hzero zStar] using hz.1,
    show 0 < P by simpa [hzero (zStar - 1)] using hz.2 (zStar - 1) (by linarith)]

/-- Existence of an optimal threshold forces `0 < P`. -/
theorem IsOptimalThreshold.pos {d C : L → ℝ} {P zStar : ℝ}
    (hz : IsOptimalThreshold d C P zStar) : 0 < P := by
  have hne : (Finset.univ : Finset L).Nonempty := Finset.univ_nonempty_iff.mpr hz.nonempty
  let z₀ := min (zStar - 1) (Finset.univ.inf' hne C - 1)
  have hzero : ccf d C z₀ = 0 :=
    ccf_of_lt_min d C hne (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  simpa [hzero] using hz.2 z₀ (lt_of_le_of_lt (min_le_left _ _) (by linarith))

/-- Under nonnegative demands, an optimal threshold implies total demand feasibility. -/
theorem IsOptimalThreshold.isDemandFeasible {d C : L → ℝ} {P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hz : IsOptimalThreshold d C P zStar) : IsDemandFeasible d P :=
  hz.1.trans (ccf_le_sum hd C zStar)

/-- Optimal threshold uniqueness: at most one real threshold satisfies `IsOptimalThreshold`. -/
theorem IsOptimalThreshold.unique {d C : L → ℝ} {P z₁ z₂ : ℝ}
    (hz₁ : IsOptimalThreshold d C P z₁) (hz₂ : IsOptimalThreshold d C P z₂) : z₁ = z₂ := by
  rcases lt_trichotomy z₁ z₂ with hlt | heq | hgt
  · linarith [hz₁.1, hz₂.2 z₁ hlt]
  · exact heq
  · linarith [hz₂.1, hz₁.2 z₂ hgt]

/-- For `0 < P ≤ ∑ ℓ, d ℓ`, there exists a unique optimal threshold `zStar`. -/
theorem existsUnique_isOptimalThreshold {d : L → ℝ} (C : L → ℝ) {P : ℝ}
    (hP : 0 < P) (hfeas : IsDemandFeasible d P) :
    ∃! zStar : ℝ, IsOptimalThreshold d C P zStar := by
  have huniv : (Finset.univ : Finset L).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    linarith [hfeas.trans_eq (by simp [hempty] : (∑ ℓ : L, d ℓ) = 0)]
  let S := Finset.univ.filter (fun ℓ : L ↦ P ≤ ccf d C (C ℓ))
  obtain ⟨ℓ_max, _, hmax_eq⟩ := Finset.exists_mem_eq_sup' huniv C
  have hS : S.Nonempty := ⟨ℓ_max, Finset.mem_filter.mpr
    ⟨Finset.mem_univ ℓ_max, (ccf_of_max_le d C huniv hmax_eq.le).symm ▸ hfeas⟩⟩
  let zStar := S.inf' hS C
  obtain ⟨ℓ_min, hℓ_min_mem, hℓ_min_eq⟩ := Finset.exists_mem_eq_inf' hS C
  have hzStar : IsOptimalThreshold d C P zStar := by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · change P ≤ ccf d C (S.inf' hS C); rw [hℓ_min_eq]; exact (Finset.mem_filter.mp hℓ_min_mem).2
    · by_cases hT : (sublevelLoads C z).Nonempty
      · obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_eq⟩ := Finset.exists_mem_eq_sup' hT C
        have hℓ₀_le_z : C ℓ₀ ≤ z := (mem_sublevelLoads C z ℓ₀).mp hℓ₀_mem
        have hℓ₀_not_S : ℓ₀ ∉ S := fun hin ↦ by linarith [Finset.inf'_le C hin]
        have hlt_P : ccf d C (C ℓ₀) < P := by
          simpa [S, not_le] using hℓ₀_not_S
        have heq_sub : sublevelLoads C z = sublevelLoads C (C ℓ₀) := by
          ext ℓ; simp only [mem_sublevelLoads]
          exact ⟨fun h ↦ hℓ₀_eq ▸ Finset.le_sup' C ((mem_sublevelLoads C z ℓ).mpr h),
            fun h ↦ h.trans hℓ₀_le_z⟩
        simpa only [ccf_eq_sum_sublevelLoads, heq_sub] using hlt_P
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        simpa [ccf_eq_sum_sublevelLoads, hT] using hP
  exact ⟨zStar, hzStar, fun z' hz' ↦ hz'.unique hzStar⟩

/-- Every optimal threshold `zStar` equals the criticality value `C ℓ` of at least one load
`ℓ : L`. -/
theorem obs_zstar {d C : L → ℝ} {P zStar : ℝ} (hz : IsOptimalThreshold d C P zStar) :
    ∃ ℓ : L, zStar = C ℓ := by
  by_contra hno; push Not at hno
  let strictSet := Finset.univ.filter (fun ℓ : L ↦ C ℓ < zStar)
  have hsub_eq : sublevelLoads C zStar = strictSet := by
    ext ℓ; simp only [mem_sublevelLoads, strictSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (hno ℓ).symm, le_of_lt⟩
  by_cases hne : strictSet.Nonempty
  · let z' := strictSet.sup' hne C
    have hz'_lt : z' < zStar := (Finset.sup'_lt_iff hne).mpr fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
    have hsub_z' : sublevelLoads C z' = strictSet := by
      ext ℓ; simp only [mem_sublevelLoads, strictSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hle ↦ hle.trans_lt hz'_lt,
        fun hlt ↦ Finset.le_sup' C (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩)⟩
    have heq_ccf : ccf d C zStar = ccf d C z' := by
      simp only [ccf_eq_sum_sublevelLoads, hsub_eq, hsub_z']
    linarith [hz.1, hz.2 z' hz'_lt]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    linarith [hz.pos, hz.1, show ccf d C zStar = 0 by simp [ccf_eq_sum_sublevelLoads, hsub_eq, hne]]

/-- Set of loads whose criticality equals `z`. -/
@[expose] noncomputable def tieSet (C : L → ℝ) (z : ℝ) : Finset L :=
  Finset.univ.filter (fun ℓ ↦ C ℓ = z)

/-- Definitional unfolding of `tieSet`. -/
theorem tieSet_def (C : L → ℝ) (z : ℝ) : tieSet C z = Finset.univ.filter (fun ℓ ↦ C ℓ = z) := rfl

@[simp]
theorem mem_tieSet (C : L → ℝ) (z : ℝ) (ℓ : L) : ℓ ∈ tieSet C z ↔ C ℓ = z := by simp [tieSet]

/-- At an optimal threshold `zStar`, the tie set `tieSet C zStar` is nonempty. -/
theorem tieSet_nonempty_of_isOptimalThreshold {d C : L → ℝ} {P zStar : ℝ}
    (hz : IsOptimalThreshold d C P zStar) : (tieSet C zStar).Nonempty :=
  let ⟨ℓ, hℓ⟩ := obs_zstar hz; ⟨ℓ, (mem_tieSet C zStar ℓ).mpr hℓ.symm⟩

private lemma ccf_eq_sum_tieSet_add_strict (d C : L → ℝ) (z : ℝ) :
    ccf d C z = (∑ ℓ ∈ tieSet C z, d ℓ) + ∑ ℓ ∈ Finset.univ.filter (fun ℓ : L ↦ C ℓ < z), d ℓ := by
  have hpart := Finset.sum_filter_add_sum_filter_not (sublevelLoads C z) (fun ℓ ↦ C ℓ = z) d
  have h1 : (sublevelLoads C z).filter (fun ℓ ↦ C ℓ = z) = tieSet C z := by
    ext ℓ; simp only [Finset.mem_filter, mem_sublevelLoads, mem_tieSet, and_iff_right_iff_imp]
    exact le_of_eq
  have h2 : (sublevelLoads C z).filter (fun ℓ ↦ ¬C ℓ = z) =
      Finset.univ.filter (fun ℓ : L ↦ C ℓ < z) := by
    ext ℓ; simp only [Finset.mem_filter, mem_sublevelLoads, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hle, hne'⟩ ↦ lt_of_le_of_ne hle hne', fun hlt' ↦ ⟨hlt'.le, hlt'.ne⟩⟩
  rw [ccf_eq_sum_sublevelLoads, ← hpart, h1, h2]

private theorem exists_mem_le_crit_of_isFeasiblePrioritySet {d C : L → ℝ} {P zStar : ℝ}
    {A : Finset L} (hd : ∀ ℓ, 0 ≤ d ℓ) (hz : IsOptimalThreshold d C P zStar)
    (hA : IsFeasiblePrioritySet d C P A) : ∃ ℓ₀ ∈ A, zStar ≤ C ℓ₀ := by
  by_contra hlt_all; push Not at hlt_all
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · linarith [hz.pos, hA.2, (Finset.sum_empty : (∑ ℓ ∈ (∅ : Finset L), d ℓ) = 0)]
  · let z' := A.sup' hAne C
    have hz'_lt : z' < zStar := (Finset.sup'_lt_iff hAne).mpr hlt_all
    have hsub : A ⊆ sublevelLoads C z' :=
      fun ℓ hℓ ↦ (mem_sublevelLoads C z' ℓ).mpr (Finset.le_sup' C hℓ)
    have hle_ccf : ∑ ℓ ∈ A, d ℓ ≤ ccf d C z' :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ ↦ hd ℓ
    linarith [hA.2, hz.2 z' hz'_lt]

/-- When load criticalities are distinct and demands are nonnegative, the sublevel set at the
optimal threshold `zStar` is an optimal priority-based set. -/
theorem isOptimalPrioritySet_sublevelLoads_of_injective {d C : L → ℝ} {P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hz : IsOptimalThreshold d C P zStar) (hC : Function.Injective C) :
    IsOptimalPrioritySet d C P (sublevelLoads C zStar) := by
  refine ⟨⟨isPriorityBased_sublevelLoads C zStar, hz.1⟩, fun A' hA' ↦ ?_⟩
  obtain ⟨ℓ₀, hℓ₀_in, hℓ₀_ge⟩ := exists_mem_le_crit_of_isFeasiblePrioritySet hd hz hA'
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_) (fun ℓ _ _ ↦ hd ℓ)
  rw [mem_sublevelLoads] at hℓ; by_contra hℓ_out
  exact hℓ_out (hC (le_antisymm (hℓ.trans hℓ₀_ge) (hA'.1 ℓ₀ hℓ₀_in ℓ hℓ_out)) ▸ hℓ₀_in)

/-- Suboptimality bound for `sublevelLoads C zStar` in the presence of criticality ties: for any
optimal (or feasible) priority-based set `AStar`, the excess shed power of `ccf d C zStar` over
`∑ ℓ ∈ AStar, d ℓ` is at most the sum over `tieSet C zStar` minus the minimum demand in
`tieSet C zStar`. -/
theorem ccf_sub_sum_le_of_isOptimalPrioritySet {d C : L → ℝ} {P zStar : ℝ} {AStar : Finset L}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hz : IsOptimalThreshold d C P zStar)
    (hA : IsOptimalPrioritySet d C P AStar) :
    ccf d C zStar - ∑ ℓ ∈ AStar, d ℓ ≤
      (∑ ℓ ∈ tieSet C zStar, d ℓ) -
        (tieSet C zStar).inf' (tieSet_nonempty_of_isOptimalThreshold hz) d := by
  classical
  let hne := tieSet_nonempty_of_isOptimalThreshold hz
  obtain ⟨ℓ₁, hℓ₁⟩ := tieSet_nonempty_of_isOptimalThreshold hz
  have hinf_le_sum : (tieSet C zStar).inf' hne d ≤ ∑ ℓ ∈ tieSet C zStar, d ℓ :=
    (Finset.inf'_le d hℓ₁).trans (Finset.single_le_sum (fun ℓ _ ↦ hd ℓ) hℓ₁)
  obtain ⟨ℓ₀, hℓ₀_in, hℓ₀_ge⟩ := exists_mem_le_crit_of_isFeasiblePrioritySet hd hz hA.1
  rcases lt_or_eq_of_le hℓ₀_ge with hlt | heq
  · have hsub : sublevelLoads C zStar ⊆ AStar := fun ℓ hℓ ↦ by
      rw [mem_sublevelLoads] at hℓ; by_contra hℓ_out; linarith [hA.1.1 ℓ₀ hℓ₀_in ℓ hℓ_out]
    have hccf_le : ccf d C zStar ≤ ∑ ℓ ∈ AStar, d ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ ↦ hd ℓ
    linarith
  · let strictSet := Finset.univ.filter (fun ℓ : L ↦ C ℓ < zStar)
    have hsplit := ccf_eq_sum_tieSet_add_strict d C zStar
    have hℓ₀_not_strict : ℓ₀ ∉ strictSet := by simp [strictSet, heq.symm]
    have hins_sub : insert ℓ₀ strictSet ⊆ AStar := fun ℓ hℓ ↦ by
      rcases Finset.mem_insert.mp hℓ with rfl | hstrict
      · exact hℓ₀_in
      · by_contra hℓ_out; linarith [hA.1.1 ℓ₀ hℓ₀_in ℓ hℓ_out, (Finset.mem_filter.mp hstrict).2]
    have hins_sum : d ℓ₀ + ∑ ℓ ∈ strictSet, d ℓ ≤ ∑ ℓ ∈ AStar, d ℓ := by
      rw [← Finset.sum_insert hℓ₀_not_strict]
      exact Finset.sum_le_sum_of_subset_of_nonneg hins_sub fun ℓ _ _ ↦ hd ℓ
    linarith [Finset.inf'_le d ((mem_tieSet C zStar ℓ₀).mpr heq.symm)]

/-- Any optimal priority-based set has total demand at most `ccf d C zStar`. -/
theorem sum_le_ccf_of_isOptimalPrioritySet {d C : L → ℝ} {P zStar : ℝ} {AStar : Finset L}
    (hz : IsOptimalThreshold d C P zStar) (hA : IsOptimalPrioritySet d C P AStar) :
    ∑ ℓ ∈ AStar, d ℓ ≤ ccf d C zStar :=
  hA.2 (sublevelLoads C zStar) ⟨isPriorityBased_sublevelLoads C zStar, hz.1⟩

end CCF

/-! ### Section III-A Illustrative Four-Load Tie Benchmark -/

/-- Demands `(1, 2, 2, 3)` of the four-load tie example in Section III-A. -/
def sec3TieDemand : Fin 4 → ℝ | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3

/-- Criticalities `(0.2, 0.3, 0.3, 0.4)` of the four-load tie example in Section III-A. -/
noncomputable def sec3TieCrit : Fin 4 → ℝ | 0 => 2 / 10 | 1 => 3 / 10 | 2 => 3 / 10 | 3 => 4 / 10

/-- In the Section III-A tie example with `P = 3`, the optimal threshold is `zStar = 3 / 10` with
`ccf = 5`, whereas `{0, 1}` is an optimal priority-based set with strictly smaller demand `3`. -/
theorem sec3Tie_ccf_ne_optimal_sum :
    IsOptimalThreshold sec3TieDemand sec3TieCrit 3 (3 / 10) ∧
      IsOptimalPrioritySet sec3TieDemand sec3TieCrit 3 ({0, 1} : Finset (Fin 4)) ∧
      ccf sec3TieDemand sec3TieCrit (3 / 10) = 5 ∧
      (∑ ℓ ∈ ({0, 1} : Finset (Fin 4)), sec3TieDemand ℓ) = 3 := by
  have hccf_at : ccf sec3TieDemand sec3TieCrit (3 / 10) = 5 := by
    rw [ccf_eq_sum_unitStep, Fin.sum_univ_four]; norm_num [sec3TieDemand, sec3TieCrit, unitStep]
  have hopt_z : IsOptimalThreshold sec3TieDemand sec3TieCrit 3 (3 / 10) := by
    refine ⟨by linarith, fun z hz ↦ ?_⟩
    rw [ccf_eq_sum_unitStep, Fin.sum_univ_four]
    have h1 : z - 3 / 10 < 0 := by linarith
    have h3 : z - 4 / 10 < 0 := by linarith
    simp only [sec3TieDemand, sec3TieCrit, unitStep_of_neg h1, unitStep_of_neg h3, mul_zero,
      add_zero]
    linarith [unitStep_le_one (z - 2 / 10)]
  have hsum01 : (∑ ℓ ∈ ({0, 1} : Finset (Fin 4)), sec3TieDemand ℓ) = 3 := by
    norm_num [sec3TieDemand]
  have hprio01 : IsPriorityBased sec3TieCrit ({0, 1} : Finset (Fin 4)) := fun ℓ hℓ ℓ' hℓ' ↦ by
    fin_cases ℓ <;> fin_cases ℓ' <;> simp_all [sec3TieCrit] <;> norm_num
  exact ⟨hopt_z, ⟨⟨hprio01, by linarith⟩, fun A' hA' ↦ by linarith [hA'.2]⟩, hccf_at, hsum01⟩

/-! ### Section III-A: Ramp Function, Separation Gap, and Lipschitz Surrogate CCF -/

/-- Positive criticality separation gap `c > 0` separating all distinct criticality levels of
`C`. -/
def IsCritGap {L : Type*} (C : L → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ ℓ ℓ' : L, C ℓ' < C ℓ → c ≤ C ℓ - C ℓ'

/-- Definitional unfolding of `IsCritGap`. -/
theorem isCritGap_def {L : Type*} (C : L → ℝ) (c : ℝ) :
    IsCritGap C c ↔ 0 < c ∧ ∀ ℓ ℓ' : L, C ℓ' < C ℓ → c ≤ C ℓ - C ℓ' := Iff.rfl

theorem isCritGap_iff {L : Type*} (C : L → ℝ) (c : ℝ) :
    IsCritGap C c ↔ 0 < c ∧ ∀ ℓ ℓ' : L, C ℓ' < C ℓ → c ≤ C ℓ - C ℓ' := Iff.rfl

/-- Canonical positive criticality gap: the minimum positive difference `C p.1 - C p.2` across
pairs of loads when `C` is nonconstant, and `1` otherwise. -/
@[expose] noncomputable def minCritGap {L : Type*} [Fintype L] (C : L → ℝ) : ℝ :=
  let diffs := (Finset.univ ×ˢ Finset.univ).filter (fun p : L × L ↦ C p.2 < C p.1)
  if h : diffs.Nonempty then diffs.inf' h (fun p ↦ C p.1 - C p.2) else 1

/-- Definitional unfolding of `minCritGap`. -/
theorem minCritGap_def {L : Type*} [Fintype L] (C : L → ℝ) :
    minCritGap C =
      let diffs := (Finset.univ ×ˢ Finset.univ).filter (fun p : L × L ↦ C p.2 < C p.1)
      if h : diffs.Nonempty then diffs.inf' h (fun p ↦ C p.1 - C p.2) else 1 := rfl

/-- `minCritGap C` is unconditionally a positive criticality separation gap for any finite load
set. -/
theorem isCritGap_minCritGap {L : Type*} [Fintype L] (C : L → ℝ) :
    IsCritGap C (minCritGap C) := by
  let diffs := (Finset.univ ×ˢ Finset.univ).filter (fun p : L × L ↦ C p.2 < C p.1)
  change IsCritGap C (if h : diffs.Nonempty then diffs.inf' h (fun p ↦ C p.1 - C p.2) else 1)
  split_ifs with h
  · refine ⟨(Finset.lt_inf'_iff h).mpr fun p hp ↦ sub_pos.mpr (Finset.mem_filter.mp hp).2,
      fun ℓ ℓ' hlt ↦ ?_⟩
    have hmem : (ℓ, ℓ') ∈ diffs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ ℓ, Finset.mem_univ ℓ'⟩, hlt⟩
    exact Finset.inf'_le (fun p : L × L ↦ C p.1 - C p.2) hmem
  · refine ⟨zero_lt_one, fun ℓ ℓ' hlt ↦ False.elim (h ⟨(ℓ, ℓ'), ?_⟩)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ ℓ, Finset.mem_univ ℓ'⟩,
      hlt⟩

/-- Piecewise-linear ramp function approximating `unitStep` over a transition width `τ`. -/
@[expose] noncomputable def ramp (τ z : ℝ) : ℝ :=
  if 0 ≤ z then 1 else if -τ ≤ z then z / τ + 1 else 0

/-- Definitional unfolding of `ramp`. -/
theorem ramp_def (τ z : ℝ) :
    ramp τ z = if 0 ≤ z then 1 else if -τ ≤ z then z / τ + 1 else 0 := rfl

theorem ramp_of_nonneg {τ z : ℝ} (hz : 0 ≤ z) : ramp τ z = 1 := by simp [ramp, hz]

@[simp]
theorem ramp_zero (τ : ℝ) : ramp τ 0 = 1 := by simp [ramp]

theorem ramp_of_neg_of_le {τ z : ℝ} (hz1 : -τ ≤ z) (hz2 : z < 0) :
    ramp τ z = z / τ + 1 := by simp [ramp, not_le.mpr hz2, hz1]

theorem ramp_of_lt_neg {τ z : ℝ} (hτ : 0 ≤ τ) (hz : z < -τ) : ramp τ z = 0 := by
  have hz_neg : ¬0 ≤ z := by linarith
  simp [ramp, hz_neg, not_le.mpr hz]

private lemma ramp_of_le_neg {τ z : ℝ} (hτ : 0 < τ) (hz : z ≤ -τ) : ramp τ z = 0 := by
  rcases lt_or_eq_of_le hz with hlt | rfl
  · exact ramp_of_lt_neg hτ.le hlt
  · rw [ramp_of_neg_of_le le_rfl (by linarith), neg_div, div_self hτ.ne']
    ring

private lemma ramp_eq_max_min {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    ramp τ z = max 0 (min 1 (z / τ + 1)) := by
  by_cases hz0 : 0 ≤ z
  · rw [ramp_of_nonneg hz0, min_eq_left (by linarith [div_nonneg hz0 hτ.le]),
      max_eq_right zero_le_one]
  · have hz_neg : z < 0 := lt_of_not_ge hz0
    rw [min_eq_right (by linarith [div_neg_of_neg_of_pos hz_neg hτ])]
    by_cases hzτ : -τ ≤ z
    · rw [ramp_of_neg_of_le hzτ hz_neg]
      have hdiv : -1 ≤ z / τ := (le_div_iff₀ hτ).mpr (by linarith)
      exact (max_eq_right (by linarith)).symm
    · have hz_lt : z < -τ := lt_of_not_ge hzτ
      rw [ramp_of_lt_neg hτ.le hz_lt]
      have hdiv : z / τ < -1 := (div_lt_iff₀ hτ).mpr (by linarith)
      exact (max_eq_left (by linarith)).symm

/-- For `0 < τ`, `ramp τ` takes nonnegative values everywhere. -/
theorem ramp_nonneg {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : 0 ≤ ramp τ z := by
  rw [ramp_eq_max_min hτ]; exact le_max_left 0 _

/-- For `0 < τ`, `ramp τ` is bounded above by `1`. -/
theorem ramp_le_one {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : ramp τ z ≤ 1 := by
  rw [ramp_eq_max_min hτ]; exact max_le zero_le_one (min_le_left 1 _)

/-- For `0 < τ`, `ramp τ` is monotone on `ℝ`. -/
theorem monotone_ramp {τ : ℝ} (hτ : 0 < τ) : Monotone (ramp τ) := fun x y hxy ↦ by
  rw [ramp_eq_max_min hτ, ramp_eq_max_min hτ]
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith [div_le_div_of_nonneg_right hxy hτ.le]))

/-- For `0 < τ`, `ramp τ` is globally `(1 / τ)`-Lipschitz. -/
theorem lipschitzWith_ramp {τ : ℝ} (hτ : 0 < τ) :
    LipschitzWith (Real.toNNReal (1 / τ)) (ramp τ) := by
  refine LipschitzWith.of_le_add_mul' (1 / τ) fun x y ↦ ?_
  rw [ramp_eq_max_min hτ, ramp_eq_max_min hτ]
  have hpos : 0 ≤ (1 / τ) * dist x y := mul_nonneg (by positivity) dist_nonneg
  refine max_le (add_nonneg (le_max_left 0 _) hpos) ?_
  by_cases hy : 1 ≤ y / τ + 1
  · rw [min_eq_left hy, max_eq_right zero_le_one]
    exact (min_le_left 1 _).trans (le_add_of_nonneg_right hpos)
  · rw [min_eq_right (le_of_not_ge hy)]
    have hdiv : (x - y) / τ ≤ dist x y / τ :=
      div_le_div_of_nonneg_right (by rw [Real.dist_eq]; exact le_abs_self (x - y)) hτ.le
    have hlin : x / τ + 1 ≤ (y / τ + 1) + (1 / τ) * dist x y := by
      have hsplit : x / τ - y / τ = (x - y) / τ := (sub_div x y τ).symm
      have hmul : dist x y / τ = (1 / τ) * dist x y := by ring
      linarith
    exact (min_le_right 1 _).trans (hlin.trans (add_le_add_left (le_max_right 0 _) _))

/-- For `0 < τ`, `ramp τ` is continuous on `ℝ`. -/
theorem continuous_ramp {τ : ℝ} (hτ : 0 < τ) : Continuous (ramp τ) :=
  (lipschitzWith_ramp hτ).continuous

private lemma lipschitzWith_sum_ramp {L : Type*} (s : Finset L) {d : L → ℝ} (hd : ∀ ℓ ∈ s, 0 ≤ d ℓ)
    (C : L → ℝ) {c : ℝ} (hc : 0 < c) :
    LipschitzWith (Real.toNNReal ((∑ ℓ ∈ s, d ℓ) / c))
      (fun z ↦ ∑ ℓ ∈ s, d ℓ * ramp c (z - C ℓ)) := by
  refine LipschitzWith.of_le_add_mul' ((∑ ℓ ∈ s, d ℓ) / c) fun x y ↦ ?_
  have hstep : ∀ ℓ ∈ s,
      d ℓ * ramp c (x - C ℓ) ≤ d ℓ * ramp c (y - C ℓ) + d ℓ * ((1 / c) * dist x y) := by
    intro ℓ hℓ
    have hlip := (lipschitzWith_ramp hc).le_add_mul (x - C ℓ) (y - C ℓ)
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, sub_sub_sub_cancel_right,
      ← Real.dist_eq] at hlip
    linarith [mul_le_mul_of_nonneg_left hlip (hd ℓ hℓ)]
  calc
    ∑ ℓ ∈ s, d ℓ * ramp c (x - C ℓ)
        ≤ ∑ ℓ ∈ s, (d ℓ * ramp c (y - C ℓ) + d ℓ * ((1 / c) * dist x y)) := Finset.sum_le_sum hstep
    _ = (∑ ℓ ∈ s, d ℓ * ramp c (y - C ℓ)) + ((∑ ℓ ∈ s, d ℓ) / c) * dist x y := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring

section SurrogateCCF

variable {L : Type*} [Fintype L]

/-- Globally Lipschitz surrogate cumulative criticality function (`\hat{f}` in Definition 3). -/
@[expose] noncomputable def surrogateCCF (d C : L → ℝ) (c z : ℝ) : ℝ := ∑ ℓ, d ℓ * ramp c (z - C ℓ)

/-- Definitional unfolding of `surrogateCCF`. -/
theorem surrogateCCF_def (d C : L → ℝ) (c z : ℝ) :
    surrogateCCF d C c z = ∑ ℓ, d ℓ * ramp c (z - C ℓ) := rfl

/-- For nonnegative demands and `0 < c`, `surrogateCCF` is nonnegative. -/
theorem surrogateCCF_nonneg {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) {c : ℝ} (hc : 0 < c)
    (z : ℝ) : 0 ≤ surrogateCCF d C c z :=
  Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hd ℓ) (ramp_nonneg hc (z - C ℓ))

/-- For nonnegative demands and `0 < c`, `surrogateCCF` is bounded above by total system demand. -/
theorem surrogateCCF_le_sum {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) {c : ℝ} (hc : 0 < c)
    (z : ℝ) : surrogateCCF d C c z ≤ ∑ ℓ, d ℓ :=
  Finset.sum_le_sum fun ℓ _ ↦ by simpa using mul_le_mul_of_nonneg_left (ramp_le_one hc _) (hd ℓ)

/-- Pointwise dominance: `ccf d C z ≤ surrogateCCF d C c z` when demands are nonnegative and
`0 < c`. -/
theorem ccf_le_surrogateCCF {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) {c : ℝ} (hc : 0 < c)
    (z : ℝ) : ccf d C z ≤ surrogateCCF d C c z := by
  rw [ccf_eq_sum_unitStep, surrogateCCF_def]
  refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_ (hd ℓ)
  by_cases h : 0 ≤ z - C ℓ
  · rw [unitStep_of_nonneg h, ramp_of_nonneg h]
  · rw [unitStep_of_neg (lt_of_not_ge h)]; exact ramp_nonneg hc (z - C ℓ)

/-- For nonnegative demands and `0 < c`, `surrogateCCF d C c` is monotone. -/
theorem monotone_surrogateCCF {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) {c : ℝ} (hc : 0 < c) :
    Monotone (surrogateCCF d C c) := fun _ _ hz ↦
  Finset.sum_le_sum fun ℓ _ ↦
    mul_le_mul_of_nonneg_left (monotone_ramp hc (sub_le_sub_right hz (C ℓ))) (hd ℓ)

/-- For nonnegative demands and `0 < c`, `surrogateCCF d C c` is globally Lipschitz with constant
`(∑ ℓ, d ℓ) / c`. -/
theorem lipschitzWith_surrogateCCF {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ) {c : ℝ}
    (hc : 0 < c) :
    LipschitzWith (Real.toNNReal ((∑ ℓ, d ℓ) / c)) (surrogateCCF d C c) :=
  lipschitzWith_sum_ramp Finset.univ (fun ℓ _ ↦ hd ℓ) C hc

/-- For `0 < c`, `surrogateCCF d C c` is continuous on `ℝ`. -/
theorem continuous_surrogateCCF (d C : L → ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (surrogateCCF d C c) := by
  refine (LipschitzWith.of_dist_le' (K := (∑ ℓ, |d ℓ|) / c) fun x y ↦ ?_).continuous
  calc
    dist (surrogateCCF d C c x) (surrogateCCF d C c y)
        = |∑ ℓ, d ℓ * (ramp c (x - C ℓ) - ramp c (y - C ℓ))| := by
          rw [Real.dist_eq, surrogateCCF_def, surrogateCCF_def, ← Finset.sum_sub_distrib]
          exact congrArg abs (Finset.sum_congr rfl fun ℓ _ ↦ (mul_sub _ _ _).symm)
    _ ≤ ∑ ℓ, |d ℓ * (ramp c (x - C ℓ) - ramp c (y - C ℓ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ, |d ℓ| * ((1 / c) * dist x y) := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (d ℓ))
          have h1 := (lipschitzWith_ramp hc).dist_le_mul (x - C ℓ) (y - C ℓ)
          rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Real.dist_eq,
            sub_sub_sub_cancel_right, ← Real.dist_eq] at h1
    _ = ((∑ ℓ, |d ℓ|) / c) * dist x y := by rw [← Finset.sum_mul]; ring

/-- At or below `inf' C - c` (with `0 < c`), `surrogateCCF d C c` vanishes. -/
theorem surrogateCCF_of_le_min_sub (d C : L → ℝ) (hne : (Finset.univ : Finset L).Nonempty)
    {c z : ℝ} (hc : 0 < c) (hz : z ≤ Finset.univ.inf' hne C - c) :
    surrogateCCF d C c z = 0 :=
  Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [ramp_of_le_neg hc (by linarith [Finset.inf'_le C (Finset.mem_univ ℓ)]), mul_zero]

/-- At or above `sup' C`, `surrogateCCF d C c` equals total system demand. -/
theorem surrogateCCF_of_max_le (d C : L → ℝ) (hne : (Finset.univ : Finset L).Nonempty)
    (c : ℝ) {z : ℝ} (hz : Finset.univ.sup' hne C ≤ z) :
    surrogateCCF d C c z = ∑ ℓ, d ℓ :=
  Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [ramp_of_nonneg (sub_nonneg.mpr ((Finset.le_sup' C (Finset.mem_univ ℓ)).trans hz)), mul_one]

/-- When `IsCritGap C c` holds, `ccf` and `surrogateCCF` coincide at every load criticality value
`C ℓ`. -/
theorem obs_fequalfhat (d : L → ℝ) {C : L → ℝ} {c : ℝ} (hc : IsCritGap C c) (ℓ : L) :
    ccf d C (C ℓ) = surrogateCCF d C c (C ℓ) := by
  rw [ccf_eq_sum_unitStep, surrogateCCF_def]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  by_cases hle : C ℓ' ≤ C ℓ
  · rw [unitStep_of_nonneg (sub_nonneg.mpr hle), ramp_of_nonneg (sub_nonneg.mpr hle)]
  · have hgap : c ≤ C ℓ' - C ℓ := hc.2 ℓ' ℓ (lt_of_not_ge hle)
    rw [unitStep_of_neg (by linarith), ramp_of_le_neg hc.1 (by linarith)]

/-- Under `0 < c`, `0 ≤ P`, and total demand feasibility, there exists a real root `zHat` solving
`surrogateCCF d C c zHat = P`. -/
theorem exists_surrogateCCF_eq {d : L → ℝ} (C : L → ℝ) {c P : ℝ}
    (hc : 0 < c) (hP : 0 ≤ P) (hfeas : IsDemandFeasible d P) :
    ∃ zHat : ℝ, surrogateCCF d C c zHat = P := by
  by_cases huniv : (Finset.univ : Finset L).Nonempty
  · rcases huniv with ⟨ℓ₀, hℓ₀⟩
    have huniv' : (Finset.univ : Finset L).Nonempty := ⟨ℓ₀, hℓ₀⟩
    let a := Finset.univ.inf' huniv' C - c
    let b := Finset.univ.sup' huniv' C
    have hab : a ≤ b := by linarith [Finset.inf'_le C hℓ₀, Finset.le_sup' C hℓ₀]
    have hmem : P ∈ Set.Icc (surrogateCCF d C c a) (surrogateCCF d C c b) := by
      rw [surrogateCCF_of_le_min_sub d C huniv' hc le_rfl,
        surrogateCCF_of_max_le d C huniv' c le_rfl]
      exact ⟨hP, hfeas⟩
    exact (intermediate_value_Icc hab (continuous_surrogateCCF d C hc).continuousOn hmem).imp
      fun _ h ↦ h.2
  · rw [Finset.not_nonempty_iff_eq_empty] at huniv
    have hP0 : P = 0 := le_antisymm (hfeas.trans_eq (by simp [huniv])) hP
    exact ⟨0, by simp [surrogateCCF_def, huniv, hP0]⟩

/-- One-sided dissipativity of `surrogateCCF d C c - P` around any root `zHat`. -/
theorem mul_surrogateCCF_sub_nonneg {d : L → ℝ} (C : L → ℝ) {c P zHat : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : 0 < c) (hroot : surrogateCCF d C c zHat = P) (z : ℝ) :
    0 ≤ (z - zHat) * (surrogateCCF d C c z - P) := by
  rw [← hroot]
  rcases le_total zHat z with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (monotone_surrogateCCF hd C hc hle))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (sub_nonpos.mpr (monotone_surrogateCCF hd C hc hle))

private lemma surrogateCCF_zStar_sub_lt {d C : L → ℝ} {c P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar) :
    surrogateCCF d C c (zStar - c) < P := by
  obtain ⟨ℓ_star, hℓ_star⟩ := obs_zstar hz
  let strictSet := Finset.univ.filter (fun ℓ : L ↦ C ℓ < zStar)
  by_cases hne : strictSet.Nonempty
  · obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_eq⟩ := Finset.exists_mem_eq_sup' hne C
    have hℓ₀_lt : C ℓ₀ < zStar := (Finset.mem_filter.mp hℓ₀_mem).2
    have hgap : c ≤ zStar - C ℓ₀ := by rw [hℓ_star] at hℓ₀_lt ⊢; exact hc.2 ℓ_star ℓ₀ hℓ₀_lt
    have heq_val : surrogateCCF d C c (zStar - c) = ccf d C (C ℓ₀) := by
      rw [obs_fequalfhat d hc ℓ₀]
      refine le_antisymm ?_ (monotone_surrogateCCF hd C hc.1 (by linarith))
      refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_ (hd ℓ)
      by_cases hℓ_lt : C ℓ < zStar
      · have hℓ_le : C ℓ ≤ C ℓ₀ :=
          hℓ₀_eq ▸ Finset.le_sup' C (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ_lt⟩)
        rw [ramp_of_nonneg (sub_nonneg.mpr hℓ_le)]; exact ramp_le_one hc.1 _
      · rw [ramp_of_le_neg hc.1 (by linarith [le_of_not_gt hℓ_lt])]; exact ramp_nonneg hc.1 _
    rw [heq_val]; exact hz.2 (C ℓ₀) hℓ₀_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : surrogateCCF d C c (zStar - c) = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
      have hge : zStar ≤ C ℓ := by
        by_contra hlt_not
        have hin : ℓ ∈ strictSet := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, lt_of_not_ge hlt_not⟩
        rw [hne] at hin; exact Finset.notMem_empty ℓ hin
      rw [ramp_of_le_neg hc.1 (by linarith), mul_zero]
    rw [hzero]; exact hz.pos

private lemma exists_tieSet_pos_demand {d C : L → ℝ} {P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hz : IsOptimalThreshold d C P zStar) :
    ∃ ℓ ∈ tieSet C zStar, 0 < d ℓ := by
  by_contra hno; push Not at hno
  have htie_zero : ∑ ℓ ∈ tieSet C zStar, d ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ le_antisymm (hno ℓ hℓ) (hd ℓ)
  let strictSet := Finset.univ.filter (fun ℓ : L ↦ C ℓ < zStar)
  have hccf_eq : ccf d C zStar = ∑ ℓ ∈ strictSet, d ℓ := by
    rw [ccf_eq_sum_tieSet_add_strict, htie_zero, zero_add]
  by_cases hne_s : strictSet.Nonempty
  · let z' := strictSet.sup' hne_s C
    have hz'_lt : z' < zStar :=
      (Finset.sup'_lt_iff hne_s).mpr fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
    have hsub_z' : sublevelLoads C z' = strictSet := by
      ext ℓ; simp only [mem_sublevelLoads, strictSet, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hle ↦ hle.trans_lt hz'_lt,
        fun hlt' ↦ Finset.le_sup' C (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt'⟩)⟩
    have hccf_z' : ccf d C z' = ∑ ℓ ∈ strictSet, d ℓ := by rw [ccf_eq_sum_sublevelLoads, hsub_z']
    linarith [hz.1, hz.2 z' hz'_lt]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_s
    rw [hne_s, Finset.sum_empty] at hccf_eq; linarith [hz.pos, hz.1]

/-- When `P < ccf d C zStar` at the optimal threshold `zStar` and `IsCritGap C c` holds, there is a
unique root `zHat : ℝ` of `surrogateCCF d C c zHat = P`, and it satisfies
`zStar - c < zHat ∧ zHat < zStar`. -/
theorem existsUnique_surrogateCCF_eq {d C : L → ℝ} {c P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hgt : P < ccf d C zStar) :
    (∃! zHat : ℝ, surrogateCCF d C c zHat = P) ∧
      ∀ zHat : ℝ, surrogateCCF d C c zHat = P → zStar - c < zHat ∧ zHat < zStar := by
  obtain ⟨zHat₀, hzHat₀⟩ := exists_surrogateCCF_eq C hc.1 hz.pos.le (hz.isDemandFeasible hd)
  obtain ⟨ℓ_star, hℓ_star⟩ := obs_zstar hz
  have hccf_zStar : surrogateCCF d C c zStar = ccf d C zStar := by
    rw [hℓ_star, obs_fequalfhat d hc ℓ_star]
  have hsub_lower : surrogateCCF d C c (zStar - c) < P := surrogateCCF_zStar_sub_lt hd hc hz
  have hbounds : ∀ z : ℝ, surrogateCCF d C c z = P → zStar - c < z ∧ z < zStar := fun z hz_eq ↦
    ⟨by by_contra hle; linarith [monotone_surrogateCCF hd C hc.1 (not_lt.mp hle)],
      by by_contra hge; linarith [monotone_surrogateCCF hd C hc.1 (not_lt.mp hge)]⟩
  obtain ⟨ℓ₁, hℓ₁_tie, hd_pos⟩ := exists_tieSet_pos_demand hd hz
  have hC₁ : C ℓ₁ = zStar := (mem_tieSet C zStar ℓ₁).mp hℓ₁_tie
  have hstrict_on : ∀ z₁ z₂ : ℝ,
      zStar - c < z₁ → z₁ < z₂ → z₂ < zStar →
        surrogateCCF d C c z₁ < surrogateCCF d C c z₂ := fun z₁ z₂ _ hz₁₂ _ ↦ by
    refine Finset.sum_lt_sum (fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      (monotone_ramp hc.1 (sub_le_sub_right hz₁₂.le (C ℓ))) (hd ℓ)) ⟨ℓ₁, Finset.mem_univ ℓ₁, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ hd_pos
    rw [hC₁, ramp_of_neg_of_le (by linarith) (by linarith),
      ramp_of_neg_of_le (by linarith) (by linarith)]
    linarith [div_lt_div_of_pos_right (sub_lt_sub_right hz₁₂ zStar) hc.1]
  refine ⟨⟨zHat₀, hzHat₀, fun z hz_eq ↦ ?_⟩, hbounds⟩
  obtain ⟨h1, h2⟩ := hbounds z hz_eq; obtain ⟨h3, h4⟩ := hbounds zHat₀ hzHat₀
  rcases lt_trichotomy z zHat₀ with hlt | heq | hgt'
  · linarith [hstrict_on z zHat₀ h1 hlt h4]
  · exact heq
  · linarith [hstrict_on zHat₀ z h3 hgt' h2]

/-- Recovery of `zStar` from any surrogate root `zHat` when `P < ccf d C zStar` (Lemma 3(1)):
`zHat < zStar`, `zStar` is the minimum criticality strictly above `zHat`, and no load has
criticality equal to `zHat`. -/
theorem lem_approxZstar_gt {d C : L → ℝ} {c P zStar zHat : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hgt : P < ccf d C zStar) (hroot : surrogateCCF d C c zHat = P) :
    zHat < zStar ∧
      (∃ hne : (Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ)).Nonempty,
        zStar = (Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ)).inf' hne C) ∧
      Finset.univ.filter (fun ℓ : L ↦ zHat ≤ C ℓ) =
        Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ) := by
  have hzHat_lt : zHat < zStar := ((existsUnique_surrogateCCF_eq hd hc hz hgt).2 zHat hroot).2
  obtain ⟨ℓ_star, hℓ_star⟩ := obs_zstar hz
  have hne : (Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ)).Nonempty :=
    ⟨ℓ_star, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ_star, hℓ_star ▸ hzHat_lt⟩⟩
  have hno_between : ∀ ℓ : L, zHat < C ℓ → zStar ≤ C ℓ := fun ℓ hℓ_gt ↦ by
    by_contra hlt
    have hge_P : P ≤ ccf d C (C ℓ) :=
      obs_fequalfhat d hc ℓ ▸ hroot ▸ monotone_surrogateCCF hd C hc.1 hℓ_gt.le
    linarith [hz.2 (C ℓ) (lt_of_not_ge hlt)]
  have hinf_eq : zStar = (Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ)).inf' hne C :=
    le_antisymm (Finset.le_inf' hne C fun ℓ hℓ ↦ hno_between ℓ (Finset.mem_filter.mp hℓ).2)
      ((Finset.inf'_le C
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ_star, hℓ_star ▸ hzHat_lt⟩)).trans_eq hℓ_star.symm)
  have hfilter_eq : Finset.univ.filter (fun ℓ : L ↦ zHat ≤ C ℓ) =
      Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
    have hccf_eq : ccf d C (C ℓ) = P := by rw [obs_fequalfhat d hc ℓ, ← heq, hroot]
    have hz_ge : zStar ≤ C ℓ := by by_contra hlt; linarith [hz.2 (C ℓ) (lt_of_not_ge hlt)]
    linarith
  exact ⟨hzHat_lt, ⟨hne, hinf_eq⟩, hfilter_eq⟩

/-- Recovery of `zStar` from any surrogate root `zHat` when `ccf d C zStar = P` and demands are
strictly positive (Lemma 3(2)): `zStar ≤ zHat` and `zStar` is the maximum criticality at most
`zHat`. -/
theorem lem_approxZstar_eq {d C : L → ℝ} {c P zStar zHat : ℝ}
    (hd : ∀ ℓ, 0 < d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (heq : ccf d C zStar = P) (hroot : surrogateCCF d C c zHat = P) :
    zStar ≤ zHat ∧
      ∃ hne : (Finset.univ.filter (fun ℓ : L ↦ C ℓ ≤ zHat)).Nonempty,
        zStar = (Finset.univ.filter (fun ℓ : L ↦ C ℓ ≤ zHat)).sup' hne C := by
  classical
  have hd0 : ∀ ℓ, 0 ≤ d ℓ := fun ℓ ↦ (hd ℓ).le
  obtain ⟨ℓ_star, hℓ_star⟩ := obs_zstar hz
  have hsur_zStar : surrogateCCF d C c zStar = P := by
    rw [hℓ_star, ← obs_fequalfhat d hc ℓ_star, ← hℓ_star, heq]
  have hzStar_le : zStar ≤ zHat := by
    by_contra hlt; have hlt' : zHat < zStar := lt_of_not_ge hlt
    have hzc : zStar - c < zHat := by
      by_contra hle
      linarith [surrogateCCF_zStar_sub_lt hd0 hc hz,
        monotone_surrogateCCF hd0 C hc.1 (not_lt.mp hle)]
    have hstrict : surrogateCCF d C c zHat < surrogateCCF d C c zStar := by
      refine Finset.sum_lt_sum (fun ℓ _ ↦ mul_le_mul_of_nonneg_left
        (monotone_ramp hc.1 (sub_le_sub_right hlt'.le (C ℓ))) (hd0 ℓ))
        ⟨ℓ_star, Finset.mem_univ ℓ_star, mul_lt_mul_of_pos_left ?_ (hd ℓ_star)⟩
      rw [← hℓ_star, sub_self, ramp_zero, ramp_of_neg_of_le (by linarith) (by linarith)]
      linarith [div_neg_of_neg_of_pos (sub_neg.mpr hlt') hc.1]
    linarith
  have hne : (Finset.univ.filter (fun ℓ : L ↦ C ℓ ≤ zHat)).Nonempty :=
    ⟨ℓ_star, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ_star, hℓ_star ▸ hzStar_le⟩⟩
  refine ⟨hzStar_le, hne, le_antisymm
    (hℓ_star.trans_le (Finset.le_sup' C
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ_star, hℓ_star ▸ hzStar_le⟩)))
    (Finset.sup'_le hne C fun ℓ hℓ ↦ ?_)⟩
  by_contra hgt; have hgt' : zStar < C ℓ := lt_of_not_ge hgt
  have hccf_le : ccf d C (C ℓ) ≤ P :=
    obs_fequalfhat d hc ℓ ▸ hroot ▸ monotone_surrogateCCF hd0 C hc.1 (Finset.mem_filter.mp hℓ).2
  have hnot_mem : ℓ ∉ sublevelLoads C zStar := by simp [not_le.mpr hgt']
  have hins : insert ℓ (sublevelLoads C zStar) ⊆ sublevelLoads C (C ℓ) :=
    Finset.insert_subset ((mem_sublevelLoads C (C ℓ) ℓ).mpr le_rfl)
      (monotone_sublevelLoads C hgt'.le)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hins fun x _ _ ↦ hd0 x
  rw [Finset.sum_insert hnot_mem, ← ccf_eq_sum_sublevelLoads, ← ccf_eq_sum_sublevelLoads] at h1
  linarith [hd ℓ]

/-- Combined recovery of `zStar` from a surrogate root `zHat` (Lemma 3): covers both
`P < ccf d C zStar` and `ccf d C zStar = P`. -/
theorem lem_approxZstar {d C : L → ℝ} {c P zStar zHat : ℝ}
    (hd : ∀ ℓ, 0 < d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hroot : surrogateCCF d C c zHat = P) :
    (P < ccf d C zStar →
      ∃ hne : (Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ)).Nonempty,
        zStar = (Finset.univ.filter (fun ℓ : L ↦ zHat < C ℓ)).inf' hne C) ∧
    (ccf d C zStar = P →
      ∃ hne : (Finset.univ.filter (fun ℓ : L ↦ C ℓ ≤ zHat)).Nonempty,
        zStar = (Finset.univ.filter (fun ℓ : L ↦ C ℓ ≤ zHat)).sup' hne C) :=
  ⟨fun hgt ↦ (lem_approxZstar_gt (fun ℓ ↦ (hd ℓ).le) hc hz hgt hroot).2.1,
    fun heq ↦ (lem_approxZstar_eq hd hc hz heq hroot).2⟩

/-- Strict isolation gap around the surrogate root `zHat` when `P < ccf d C zStar`
(Equation (32)): there exists `ε > 0` such that no load criticality lies in
`[zHat - ε, zHat + ε]`. -/
theorem exists_pos_isolation_gap {d C : L → ℝ} {c P zStar zHat : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hgt : P < ccf d C zStar) (hroot : surrogateCCF d C c zHat = P) :
    ∃ ε > 0, ∀ ℓ : L, ¬(zHat - ε ≤ C ℓ ∧ C ℓ ≤ zHat + ε) := by
  obtain ⟨hzHat_lt, ⟨hne_gt, hinf_eq⟩, hfilter_eq⟩ := lem_approxZstar_gt hd hc hz hgt hroot
  have hne_ne : ∀ ℓ : L, C ℓ ≠ zHat := fun ℓ heq ↦ by
    have hin : ℓ ∈ Finset.univ.filter (fun x : L ↦ zHat ≤ C x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, heq.symm.le⟩
    rw [hfilter_eq, Finset.mem_filter] at hin; exact hin.2.ne' heq
  let below := Finset.univ.filter (fun ℓ : L ↦ C ℓ ≤ zHat)
  by_cases hne_le : below.Nonempty
  · obtain ⟨ℓ_b, hℓ_b_mem, hℓ_b_eq⟩ := Finset.exists_mem_eq_sup' hne_le C
    have hz'_lt : below.sup' hne_le C < zHat :=
      hℓ_b_eq ▸ lt_of_le_of_ne (Finset.mem_filter.mp hℓ_b_mem).2 (hne_ne ℓ_b)
    let ε := min (zHat - below.sup' hne_le C) (zStar - zHat) / 2
    refine ⟨ε, by positivity, fun ℓ ⟨h1, h2⟩ ↦ ?_⟩
    rcases le_or_gt (C ℓ) zHat with hle | hgt'
    · have hin : ℓ ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hle⟩
      have hle_z' : C ℓ ≤ below.sup' hne_le C := Finset.le_sup' C hin
      have hmin : ε ≤ (zHat - below.sup' hne_le C) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    · have hin : ℓ ∈ Finset.univ.filter (fun x : L ↦ zHat < C x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hgt'⟩
      have hge_zStar : zStar ≤ C ℓ := hinf_eq ▸ Finset.inf'_le C hin
      have hmin : ε ≤ (zStar - zHat) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_le
    refine ⟨(zStar - zHat) / 2, by linarith, fun ℓ ⟨_, h2⟩ ↦ ?_⟩
    have hgt' : zHat < C ℓ := by
      by_contra hle
      have hin : ℓ ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, not_lt.mp hle⟩
      rw [hne_le] at hin; exact Finset.notMem_empty ℓ hin
    have hin : ℓ ∈ Finset.univ.filter (fun x : L ↦ zHat < C x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hgt'⟩
    have hge_zStar : zStar ≤ C ℓ := hinf_eq ▸ Finset.inf'_le C hin
    linarith

/-- Whenever `C` avoids `[zHat - ε, zHat + ε]` and `|x - zHat| < ε`, the threshold comparison
`x ≤ C ℓ` coincides with `zHat ≤ C ℓ` for every load `ℓ`. -/
theorem le_crit_iff_of_abs_sub_lt {L : Type*} (C : L → ℝ) {zHat x ε : ℝ}
    (hgap : ∀ ℓ : L, ¬(zHat - ε ≤ C ℓ ∧ C ℓ ≤ zHat + ε)) (hx : |x - zHat| < ε) (ℓ : L) :
    x ≤ C ℓ ↔ zHat ≤ C ℓ := by
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  exact ⟨fun _ ↦ by by_contra hlt; exact hgap ℓ ⟨by linarith, by linarith⟩,
    fun _ ↦ by by_contra hlt; exact hgap ℓ ⟨by linarith, by linarith⟩⟩

end SurrogateCCF

/-! ### Section III-A: Negative-Root Benchmark for Lemma 3 -/

/-- Concrete two-load counterexample (`d = ![2, 2]`, `C = ![1 / 10, 6 / 10]`, `c = 1 / 2`,
`P = 1`) satisfying all standing assumptions (`d > 0`, `C ∈ [0, 1]`, `IsCritGap C c`,
`IsDemandFeasible d P`, `P < ccf d C zStar`) for which `surrogateCCF d C c 0 = 8 / 5 > 0` and the
unique root solving `surrogateCCF d C c zHat = P` is `zHat = -3 / 20 < 0`. -/
theorem counterexample_surrogateCCF_neg_root :
    let d : Fin 2 → ℝ := ![2, 2]
    let C : Fin 2 → ℝ := ![1 / 10, 6 / 10]
    let c : ℝ := 1 / 2
    let P : ℝ := 1
    (∀ ℓ, 0 < d ℓ) ∧ (∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ 1) ∧ IsCritGap C c ∧ IsDemandFeasible d P ∧
      IsOptimalThreshold d C P (1 / 10) ∧ P < ccf d C (1 / 10) ∧ surrogateCCF d C c 0 = 8 / 5 ∧
      surrogateCCF d C c (-3 / 20) = P ∧ (∀ z : ℝ, surrogateCCF d C c z = P → z = -3 / 20) ∧
      ¬∃ zHat : ℝ, 0 ≤ zHat ∧ surrogateCCF d C c zHat = P := by
  dsimp only
  have hd_pos : ∀ ℓ : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num
  have hC_bounds : ∀ ℓ : Fin 2,
      0 ≤ (![1 / 10, 6 / 10] : Fin 2 → ℝ) ℓ ∧ (![1 / 10, 6 / 10] : Fin 2 → ℝ) ℓ ≤ 1 :=
    fun ℓ ↦ by fin_cases ℓ <;> norm_num
  have hgap : IsCritGap (![1 / 10, 6 / 10] : Fin 2 → ℝ) (1 / 2) :=
    ⟨by norm_num, fun ℓ ℓ' hlt ↦ by fin_cases ℓ <;> fin_cases ℓ' <;> dsimp at hlt ⊢ <;> linarith⟩
  have hfeas : IsDemandFeasible (![2, 2] : Fin 2 → ℝ) 1 := by
    rw [isDemandFeasible_iff, Fin.sum_univ_two]; norm_num
  have hccf_at : ccf (![2, 2] : Fin 2 → ℝ) (![1 / 10, 6 / 10] : Fin 2 → ℝ) (1 / 10) = 2 := by
    rw [ccf_eq_sum_unitStep, Fin.sum_univ_two]; norm_num [unitStep]
  have hopt :
      IsOptimalThreshold (![2, 2] : Fin 2 → ℝ) (![1 / 10, 6 / 10] : Fin 2 → ℝ) 1 (1 / 10) :=
    ⟨by linarith, fun z hz ↦ by
      have hzero : ccf (![2, 2] : Fin 2 → ℝ) (![1 / 10, 6 / 10] : Fin 2 → ℝ) z = 0 :=
        ccf_eq_zero_of_forall_lt _ _ fun ℓ ↦ by fin_cases ℓ <;> dsimp <;> linarith
      linarith⟩
  have hsur0 :
      surrogateCCF (![2, 2] : Fin 2 → ℝ) (![1 / 10, 6 / 10] : Fin 2 → ℝ) (1 / 2) 0 = 8 / 5 := by
    rw [surrogateCCF_def, Fin.sum_univ_two]; norm_num [ramp]
  have hsur_root :
      surrogateCCF (![2, 2] : Fin 2 → ℝ) (![1 / 10, 6 / 10] : Fin 2 → ℝ) (1 / 2) (-3 / 20) = 1 := by
    rw [surrogateCCF_def, Fin.sum_univ_two]; norm_num [ramp]
  have huniq : ∀ z : ℝ,
      surrogateCCF (![2, 2] : Fin 2 → ℝ) (![1 / 10, 6 / 10] : Fin 2 → ℝ) (1 / 2) z = 1 →
        z = -3 / 20 := by
    obtain ⟨⟨_, _, huniq₀⟩, _⟩ :=
      existsUnique_surrogateCCF_eq (fun ℓ ↦ (hd_pos ℓ).le) hgap hopt (by linarith)
    exact fun z hz ↦ (huniq₀ z hz).trans (huniq₀ (-3 / 20) hsur_root).symm
  exact ⟨hd_pos, hC_bounds, hgap, hfeas, hopt, by linarith, hsur0, hsur_root, huniq,
    fun ⟨zHat, _, hzHat_eq⟩ ↦ by linarith [huniq zHat hzHat_eq]⟩

/-! ### Section III-A–B: Regional CCFs, Surrogates, and Regional Minimum Criticality -/

section RegionalCCF

variable {L Reg : Type*} [Fintype L]

/-- Local cumulative criticality function `f_j` of region `j`. -/
@[expose] noncomputable def regionalCCF (regOf : L → Reg) (d C : L → ℝ) (j : Reg) (z : ℝ) : ℝ :=
  ∑ ℓ ∈ regionLoads regOf j, d ℓ * unitStep (z - C ℓ)

/-- Definitional unfolding of `regionalCCF`. -/
theorem regionalCCF_def (regOf : L → Reg) (d C : L → ℝ) (j : Reg) (z : ℝ) :
    regionalCCF regOf d C j z = ∑ ℓ ∈ regionLoads regOf j, d ℓ * unitStep (z - C ℓ) := rfl

/-- Filter-sum representation of `regionalCCF`. -/
theorem regionalCCF_eq_sum_filter (regOf : L → Reg) (d C : L → ℝ) (j : Reg) (z : ℝ) :
    regionalCCF regOf d C j z = ∑ ℓ ∈ (regionLoads regOf j).filter (fun ℓ ↦ C ℓ ≤ z), d ℓ :=
  (sum_filter_le_eq_sum_unitStep (regionLoads regOf j) d C z).symm

/-- Summing `regionalCCF` across all regions recovers the global `ccf`. -/
theorem sum_regionalCCF [Fintype Reg] (regOf : L → Reg) (d C : L → ℝ) (z : ℝ) :
    ∑ j : Reg, regionalCCF regOf d C j z = ccf d C z := by
  rw [ccf_eq_sum_unitStep]; exact sum_regionLoads regOf (fun ℓ ↦ d ℓ * unitStep (z - C ℓ))

/-- Local Lipschitz surrogate cumulative criticality function `\hat{f}_j` of region `j`. -/
@[expose] noncomputable def regionalSurrogateCCF (regOf : L → Reg) (d C : L → ℝ) (c : ℝ) (j : Reg)
    (z : ℝ) : ℝ :=
  ∑ ℓ ∈ regionLoads regOf j, d ℓ * ramp c (z - C ℓ)

/-- Definitional unfolding of `regionalSurrogateCCF`. -/
theorem regionalSurrogateCCF_def (regOf : L → Reg) (d C : L → ℝ) (c : ℝ) (j : Reg) (z : ℝ) :
    regionalSurrogateCCF regOf d C c j z = ∑ ℓ ∈ regionLoads regOf j, d ℓ * ramp c (z - C ℓ) := rfl

/-- Summing `regionalSurrogateCCF` across all regions recovers `surrogateCCF`. -/
theorem sum_regionalSurrogateCCF [Fintype Reg] (regOf : L → Reg) (d C : L → ℝ) (c z : ℝ) :
    ∑ j : Reg, regionalSurrogateCCF regOf d C c j z = surrogateCCF d C c z :=
  sum_regionLoads regOf (fun ℓ ↦ d ℓ * ramp c (z - C ℓ))

/-- For nonnegative demands and `0 < c`, `regionalSurrogateCCF` is nonnegative. -/
theorem regionalSurrogateCCF_nonneg (regOf : L → Reg) {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ)
    {c : ℝ} (hc : 0 < c) (j : Reg) (z : ℝ) :
    0 ≤ regionalSurrogateCCF regOf d C c j z :=
  Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hd ℓ) (ramp_nonneg hc (z - C ℓ))

/-- For nonnegative demands and `0 < c`, `regionalSurrogateCCF` is bounded above by the regional
demand sum. -/
theorem regionalSurrogateCCF_le_sum (regOf : L → Reg) {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (C : L → ℝ)
    {c : ℝ} (hc : 0 < c) (j : Reg) (z : ℝ) :
    regionalSurrogateCCF regOf d C c j z ≤ ∑ ℓ ∈ regionLoads regOf j, d ℓ :=
  Finset.sum_le_sum fun ℓ _ ↦ by simpa using mul_le_mul_of_nonneg_left (ramp_le_one hc _) (hd ℓ)

/-- For nonnegative demands and `0 < c`, `regionalSurrogateCCF` is globally Lipschitz with constant
`(∑ ℓ ∈ regionLoads regOf j, d ℓ) / c`. -/
theorem lipschitzWith_regionalSurrogateCCF (regOf : L → Reg) {d : L → ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ)
    (C : L → ℝ) {c : ℝ} (hc : 0 < c) (j : Reg) :
    LipschitzWith (Real.toNNReal ((∑ ℓ ∈ regionLoads regOf j, d ℓ) / c))
      (regionalSurrogateCCF regOf d C c j) :=
  lipschitzWith_sum_ramp (regionLoads regOf j) (fun ℓ _ ↦ hd ℓ) C hc

/-- Regional minimum criticality among loads in region `j` with criticality at least `x`, valued in
`WithTop ℝ` (`⊤` when region `j` has no load with `x ≤ C ℓ`). -/
@[expose] noncomputable def regionalMinCrit (regOf : L → Reg) (C : L → ℝ) (j : Reg)
    (x : ℝ) : WithTop ℝ :=
  ((regionLoads regOf j).filter (fun ℓ ↦ x ≤ C ℓ)).inf (fun ℓ ↦ (C ℓ : WithTop ℝ))

/-- Definitional unfolding of `regionalMinCrit`. -/
theorem regionalMinCrit_def (regOf : L → Reg) (C : L → ℝ) (j : Reg) (x : ℝ) :
    regionalMinCrit regOf C j x =
      ((regionLoads regOf j).filter (fun ℓ ↦ x ≤ C ℓ)).inf (fun ℓ ↦ (C ℓ : WithTop ℝ)) := rfl

/-- When region `j` contains at least one load with `x ≤ C ℓ`, `regionalMinCrit` coerces
`Finset.inf'`. -/
theorem regionalMinCrit_eq_coe_inf' (regOf : L → Reg) (C : L → ℝ) (j : Reg) (x : ℝ)
    (hne : ((regionLoads regOf j).filter (fun ℓ ↦ x ≤ C ℓ)).Nonempty) :
    regionalMinCrit regOf C j x =
      WithTop.some (((regionLoads regOf j).filter (fun ℓ ↦ x ≤ C ℓ)).inf' hne C) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℓ₀, hℓ₀, hmin⟩ := Finset.exists_mem_eq_inf' hne C
    exact (Finset.inf_le hℓ₀).trans_eq (congrArg WithTop.some hmin.symm)
  · exact Finset.le_inf fun ℓ hℓ ↦ WithTop.coe_le_coe.mpr (Finset.inf'_le C hℓ)

/-- When region `j` has no load with `x ≤ C ℓ`, `regionalMinCrit` equals `⊤`. -/
theorem regionalMinCrit_eq_top (regOf : L → Reg) (C : L → ℝ) (j : Reg) (x : ℝ)
    (hemp : (regionLoads regOf j).filter (fun ℓ ↦ x ≤ C ℓ) = ∅) :
    regionalMinCrit regOf C j x = ⊤ := by
  rw [regionalMinCrit_def, hemp, Finset.inf_empty]

/-- If `x` and `y` induce the same regional superlevel load subset in region `j`, their
`regionalMinCrit` values coincide. -/
theorem regionalMinCrit_eq_of_forall_iff (regOf : L → Reg) (C : L → ℝ) (j : Reg) {x y : ℝ}
    (hiff : ∀ ℓ ∈ regionLoads regOf j, x ≤ C ℓ ↔ y ≤ C ℓ) :
    regionalMinCrit regOf C j x = regionalMinCrit regOf C j y := by
  rw [regionalMinCrit_def, regionalMinCrit_def]; congr 1; ext ℓ
  simp only [Finset.mem_filter]; exact and_congr_right (hiff ℓ)

/-- Global min-consensus recovery of `zStar` across regions (Equation (11)): when `P < ccf d C
zStar` and `surrogateCCF d C c zHat = P`, the infimum
of `regionalMinCrit` across all regions equals `(zStar : WithTop ℝ)`. -/
theorem inf_regionalMinCrit_eq_zStar [Fintype Reg] (regOf : L → Reg) {d C : L → ℝ}
    {c P zStar zHat : ℝ} (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c)
    (hz : IsOptimalThreshold d C P zStar) (hgt : P < ccf d C zStar)
    (hroot : surrogateCCF d C c zHat = P) :
    Finset.univ.inf (fun j : Reg ↦ regionalMinCrit regOf C j zHat) = (zStar : WithTop ℝ) := by
  obtain ⟨_, ⟨hne_gt, hinf_eq⟩, hfilter_eq⟩ := lem_approxZstar_gt hd hc hz hgt hroot
  refine le_antisymm ?_ ?_
  · obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_eq⟩ := Finset.exists_mem_eq_inf' hne_gt C
    have hmem_reg : ℓ₀ ∈ (regionLoads regOf (regOf ℓ₀)).filter (fun ℓ ↦ zHat ≤ C ℓ) :=
      Finset.mem_filter.mpr ⟨(mem_regionLoads regOf _ ℓ₀).mpr rfl,
        (Finset.mem_filter.mp hℓ₀_mem).2.le⟩
    exact (Finset.inf_le (Finset.mem_univ _)).trans
      ((Finset.inf_le hmem_reg).trans_eq (by rw [hinf_eq, hℓ₀_eq]))
  · refine Finset.le_inf fun j _ ↦ Finset.le_inf fun ℓ hℓ ↦ ?_
    have hmem_ge : ℓ ∈ Finset.univ.filter (fun x : L ↦ zHat ≤ C x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, (Finset.mem_filter.mp hℓ).2⟩
    rw [hfilter_eq] at hmem_ge
    exact WithTop.coe_le_coe.mpr (hinf_eq ▸ Finset.inf'_le C hmem_ge)

end RegionalCCF

end Papers.arxiv_2412_18033

end
