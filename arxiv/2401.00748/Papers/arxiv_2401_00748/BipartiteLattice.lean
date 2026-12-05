module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, "Sequential choice
   functions and stability problems", arXiv:2401.00748 (v1), https://arxiv.org/abs/2401.00748v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_00748/README.md.
-/

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2401_00748.ContractNetwork
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Bipartite Stability Lattice, Alkan–Fleiner Join, and Rural Hospitals Invariance

This module formalizes collective firm and worker choice operators on bipartite Plott stability
problems, Fleiner's monotone fixed-point operator and the extremal (worker-optimal and
firm-optimal) stable contract systems, Rural Hospitals cardinality and unmatched-worker invariance,
and the explicit Alkan–Fleiner join and lattice structure on stable contract systems under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00748.Problem.firmChoiceContracts`,
  `Papers.arxiv_2401_00748.Problem.workerChoiceContracts`,
  `Papers.arxiv_2401_00748.Problem.agentMenu_firmChoiceContracts_inl`,
  `Papers.arxiv_2401_00748.Problem.agentMenu_workerChoiceContracts_inr`: collective firm and
  worker choice operators `C_M(X)` and `C_W(Y)` on ambient contract sets.
* `Papers.arxiv_2401_00748.Problem.firmJoinContracts`,
  `Papers.arxiv_2401_00748.Problem.workerBestContracts`,
  `Papers.arxiv_2401_00748.Problem.isStable_firmJoinContracts`: explicit Alkan–Fleiner firm-join
  `C_M(S ∪ T)` and worker-best `C_W(S ∪ T)` contract sets, double-counting partition identities,
  and stability of `firmJoinContracts` for linear workers and cardinally monotone firms.
* `Papers.arxiv_2401_00748.Problem.fleinerOperator`,
  `Papers.arxiv_2401_00748.Problem.isStable_firmChoiceContracts_of_fleinerOperator_eq`,
  `Papers.arxiv_2401_00748.StableSystem.orderBotOfBipartite`,
  `Papers.arxiv_2401_00748.StableSystem.orderTopOfBipartite`,
  `Papers.arxiv_2401_00748.StableSystem.boundedOrderOfBipartite`: Fleiner's monotone operator and
  extremal stable systems of a bipartite Plott problem.
* `Papers.arxiv_2401_00748.StableSystem.ncard_agentMenu_inl_eq`,
  `Papers.arxiv_2401_00748.StableSystem.ncard_agentMenu_inr_eq`,
  `Papers.arxiv_2401_00748.StableSystem.agentMenu_inr_eq_empty_iff`: Rural Hospitals firm/worker
  contract-count invariance and unmatched-worker invariance across all stable systems.
* `Papers.arxiv_2401_00748.StableSystem.semilatticeSupOfBipartite`,
  `Papers.arxiv_2401_00748.StableSystem.contracts_sup`,
  `Papers.arxiv_2401_00748.StableSystem.agentMenu_sup_inl`,
  `Papers.arxiv_2401_00748.StableSystem.latticeOfBipartite`,
  `Papers.arxiv_2401_00748.StableSystem.toPartialOrder_semilatticeSupOfBipartite`,
  `Papers.arxiv_2401_00748.StableSystem.toSemilatticeSup_latticeOfBipartite`: explicit
  Alkan–Fleiner join-semilattice and complete finite lattice structure on `(St(I), ≼_M)`.

## Source correspondence

* Section 4 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 323–326):
  Fleiner fixed-point characterization, explicit Alkan–Fleiner join `(S ∨ T)(m) = C_m(S(m) ∪ T(m))`,
  and lattice structure on `(St(I), ≼_M)` when workers are linear and firms are cardinally monotone.
* Section 5 of `arXiv:2401.00748v1` (`sequent-3.tex`, line 334):
  Rural Hospitals invariance of workers left without contracts across all stable systems when firms
  are cardinally monotone.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-! ### Alkan–Fleiner Join, Rural Hospitals Invariance, Fleiner Operator, and Stability Lattice -/

section BipartiteLattice

private theorem sum_le_sum_nat {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h₁ := hle a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    omega

private theorem sum_eq_of_le_of_sum_eq {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ g i) (hsum : ∑ i ∈ s, f i = ∑ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ h; exact False.elim (Finset.notMem_empty _ h)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at hsum
    have hleA := hle a (Finset.mem_insert_self a s)
    have hleS := sum_le_sum_nat fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    intro i hi; rcases Finset.mem_insert.mp hi with rfl | hiS
    · omega
    · exact ih (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)) (by omega) i hiS

namespace Problem

variable {M W E : Type*}

/-- Collective firm choice `C_M(X) = ⋃_m C_m(X(m))` on an ambient contract set `X : Set E`. -/
@[expose] def firmChoiceContracts (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (X : Set E) :
    Set E := {e : E | ⟨e, hBip.participates_firm e⟩ ∈
      I.choice (Sum.inl (hBip.firm e)) (I.agentMenu (Sum.inl (hBip.firm e)) X)}

/-- Definitional unfolding of `firmChoiceContracts`. -/
theorem firmChoiceContracts_def (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (X : Set E) :
    I.firmChoiceContracts hBip X = {e : E | ⟨e, hBip.participates_firm e⟩ ∈
      I.choice (Sum.inl (hBip.firm e)) (I.agentMenu (Sum.inl (hBip.firm e)) X)} := by rfl

/-- Membership characterization for `firmChoiceContracts`. -/
@[simp, grind =] theorem mem_firmChoiceContracts_iff (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (X : Set E) (e : E) : e ∈ I.firmChoiceContracts hBip X ↔ ⟨e, hBip.participates_firm e⟩ ∈
      I.choice (Sum.inl (hBip.firm e)) (I.agentMenu (Sum.inl (hBip.firm e)) X) := Iff.rfl

/-- Collective worker choice `C_W(Y) = ⋃_w C_w(Y(w))` on an ambient contract set `Y : Set E`. -/
@[expose] def workerChoiceContracts (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (Y : Set E) :
    Set E := {e : E | ⟨e, hBip.participates_worker e⟩ ∈
      I.choice (Sum.inr (hBip.worker e)) (I.agentMenu (Sum.inr (hBip.worker e)) Y)}

/-- Definitional unfolding of `workerChoiceContracts`. -/
theorem workerChoiceContracts_def (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (Y : Set E) :
    I.workerChoiceContracts hBip Y = {e : E | ⟨e, hBip.participates_worker e⟩ ∈
      I.choice (Sum.inr (hBip.worker e)) (I.agentMenu (Sum.inr (hBip.worker e)) Y)} := by rfl

/-- Membership characterization for `workerChoiceContracts`. -/
@[simp, grind =] theorem mem_workerChoiceContracts_iff (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (Y : Set E) (e : E) :
    e ∈ I.workerChoiceContracts hBip Y ↔ ⟨e, hBip.participates_worker e⟩ ∈
      I.choice (Sum.inr (hBip.worker e)) (I.agentMenu (Sum.inr (hBip.worker e)) Y) := Iff.rfl

/-- Firm `m`'s menu in `firmChoiceContracts` is `C_m(X(m))`. -/
@[simp, grind =] theorem agentMenu_firmChoiceContracts_inl (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (X : Set E) (m : M) :
    I.agentMenu (Sum.inl m) (I.firmChoiceContracts hBip X) =
      I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) X) := by
  ext ⟨e, hm⟩; have hEq := hBip.participates_inl_iff.mp hm; subst hEq
  exact Frame.mem_agentMenu_iff I.toFrame _ _ ⟨e, hm⟩

/-- Worker `w`'s menu in `workerChoiceContracts` is `C_w(Y(w))`. -/
@[simp, grind =] theorem agentMenu_workerChoiceContracts_inr (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (Y : Set E) (w : W) :
    I.agentMenu (Sum.inr w) (I.workerChoiceContracts hBip Y) =
      I.choice (Sum.inr w) (I.agentMenu (Sum.inr w) Y) := by
  ext ⟨e, hw⟩; have hEq := hBip.participates_inr_iff.mp hw; subst hEq
  exact Frame.mem_agentMenu_iff I.toFrame _ _ ⟨e, hw⟩

/-- Explicit Alkan–Fleiner firm-join contract set selecting `C_m((S ∪ T)(m))` for each firm `m`. -/
@[expose] def firmJoinContracts (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (S T : Set E) :
    Set E := I.firmChoiceContracts hBip (S ∪ T)

/-- Definitional unfolding of `firmJoinContracts`. -/
theorem firmJoinContracts_def (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (S T : Set E) :
    I.firmJoinContracts hBip S T = {e : E | ⟨e, hBip.participates_firm e⟩ ∈
      I.choice (Sum.inl (hBip.firm e)) (I.agentMenu (Sum.inl (hBip.firm e)) (S ∪ T))} := by rfl

/-- Membership characterization for `firmJoinContracts`. -/
@[simp, grind =] theorem mem_firmJoinContracts_iff (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (S T : Set E) (e : E) : e ∈ I.firmJoinContracts hBip S T ↔ ⟨e, hBip.participates_firm e⟩ ∈
      I.choice (Sum.inl (hBip.firm e)) (I.agentMenu (Sum.inl (hBip.firm e)) (S ∪ T)) := Iff.rfl

/-- Firm `m`'s menu in `firmJoinContracts` is `C_m(S(m) ∪ T(m))`. -/
@[simp, grind =] theorem agentMenu_firmJoinContracts_inl (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (S T : Set E) (m : M) :
    I.agentMenu (Sum.inl m) (I.firmJoinContracts hBip S T) =
      I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) S ∪ I.agentMenu (Sum.inl m) T) := by
  rw [firmJoinContracts, I.agentMenu_firmChoiceContracts_inl hBip, I.agentMenu_union]

/-- `firmJoinContracts` is contained in `S ∪ T`. -/
theorem firmJoinContracts_subset_union (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (S T : Set E) : I.firmJoinContracts hBip S T ⊆ S ∪ T :=
  fun _ he ↦ (I.mem_agentMenu_iff _ _ _).mp ((I.choice _).apply_subset _ he)

/-- `firmJoinContracts` is symmetric in `S` and `T`. -/
theorem firmJoinContracts_comm (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (S T : Set E) :
    I.firmJoinContracts hBip S T = I.firmJoinContracts hBip T S := by
  rw [firmJoinContracts, firmJoinContracts, Set.union_comm]

/-- Worker-side best contract set selecting `C_w((S ∪ T)(w))` for each worker `w`. -/
@[expose] def workerBestContracts (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (S T : Set E) :
    Set E := I.workerChoiceContracts hBip (S ∪ T)

/-- Definitional unfolding of `workerBestContracts`. -/
theorem workerBestContracts_def (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (S T : Set E) :
    I.workerBestContracts hBip S T = {e : E | ⟨e, hBip.participates_worker e⟩ ∈
      I.choice (Sum.inr (hBip.worker e)) (I.agentMenu (Sum.inr (hBip.worker e)) (S ∪ T))} := by rfl

/-- Membership characterization for `workerBestContracts`. -/
@[simp, grind =] theorem mem_workerBestContracts_iff (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (S T : Set E) (e : E) : e ∈ I.workerBestContracts hBip S T ↔ ⟨e, hBip.participates_worker e⟩ ∈
      I.choice (Sum.inr (hBip.worker e)) (I.agentMenu (Sum.inr (hBip.worker e)) (S ∪ T)) := Iff.rfl

/-- Worker `w`'s menu in `workerBestContracts` is `C_w(S(w) ∪ T(w))`. -/
@[simp, grind =] theorem agentMenu_workerBestContracts_inr (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (S T : Set E) (w : W) :
    I.agentMenu (Sum.inr w) (I.workerBestContracts hBip S T) =
      I.choice (Sum.inr w) (I.agentMenu (Sum.inr w) S ∪ I.agentMenu (Sum.inr w) T) := by
  rw [workerBestContracts, I.agentMenu_workerChoiceContracts_inr hBip, I.agentMenu_union]

/-- `workerBestContracts` is contained in `S ∪ T`. -/
theorem workerBestContracts_subset_union (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (S T : Set E) : I.workerBestContracts hBip S T ⊆ S ∪ T :=
  fun _ he ↦ (I.mem_agentMenu_iff _ _ _).mp ((I.choice _).apply_subset _ he)

/-- `workerBestContracts` is symmetric in `S` and `T`. -/
theorem workerBestContracts_comm (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (S T : Set E) :
    I.workerBestContracts hBip S T = I.workerBestContracts hBip T S := by
  rw [workerBestContracts, workerBestContracts, Set.union_comm]

private theorem mem_of_mem_firmJoin_and_workerBest {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    {A B : Set E} (hStA : I.IsStable A) {e : E} (heJ : e ∈ I.firmJoinContracts hBip A B)
    (heW : e ∈ I.workerBestContracts hBip A B) : e ∈ A := by
  have hSub : A ∪ {e} ⊆ A ∪ B := Set.union_subset Set.subset_union_left
    (Set.singleton_subset_iff.mpr (I.firmJoinContracts_subset_union hBip A B heJ))
  have hDes : ∀ (a : M ⊕ W) (ha : I.participates a e),
      ⟨e, ha⟩ ∈ I.choice a (I.agentMenu a (A ∪ B)) → I.IsDesirableFor a A e ha := fun a ha hMem ↦ by
    rw [Problem.isDesirableFor_iff, ChoiceFunction.isDesirable_iff,
      ← I.agentMenu_union_singleton_of_participates ha]
    exact (ChoiceFunction.isSubstitutable_iff _).mp (I.isSubstitutable a)
      (I.agentMenu_mono a hSub) ⟨hMem, (I.mem_agentMenu_iff _ _ _).mpr (Or.inr rfl)⟩
  by_contra heNotA
  exact ((I.isStable_iff A).mp hStA).2 e ((hBip.isBlocking_iff A e).mpr
    ⟨heNotA, hDes _ _ heJ, hDes _ _ heW⟩)

/-- For stable systems `S, T`, the intersection `firmJoinContracts ∩ workerBestContracts` lies in
`S.contracts ∩ T.contracts`. -/
theorem firmJoinContracts_inter_workerBestContracts_subset {I : Problem (M ⊕ W) E}
    (hBip : I.IsBipartite) (S T : StableSystem I) :
    I.firmJoinContracts hBip S.contracts T.contracts ∩
      I.workerBestContracts hBip S.contracts T.contracts ⊆ S.contracts ∩ T.contracts :=
  fun _ ⟨heJ, heW⟩ ↦ ⟨mem_of_mem_firmJoin_and_workerBest hBip S.isStable heJ heW,
    mem_of_mem_firmJoin_and_workerBest hBip T.isStable
      (I.firmJoinContracts_comm hBip S.contracts T.contracts ▸ heJ)
      (I.workerBestContracts_comm hBip S.contracts T.contracts ▸ heW)⟩

section JoinStability

variable [Finite E] {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
  (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
  (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
include hLinW hCardM

private theorem doubleCount_equalities (S T : StableSystem I) :
    let J := I.firmJoinContracts hBip S.contracts T.contracts
    let B := I.workerBestContracts hBip S.contracts T.contracts
    (∀ m : M, (I.agentMenu (Sum.inl m) S.contracts).ncard = (I.agentMenu (Sum.inl m) J).ncard) ∧
      (∀ w : W, (I.agentMenu (Sum.inr w) S.contracts).ncard = (I.agentMenu (Sum.inr w) B).ncard) ∧
      J ∪ B = S.contracts ∪ T.contracts ∧ J ∩ B = S.contracts ∩ T.contracts := by
  intro J B
  have hLeM : ∀ (U : StableSystem I) (m : M), U.contracts ⊆ S.contracts ∪ T.contracts →
      (I.agentMenu (Sum.inl m) U.contracts).ncard ≤ (I.agentMenu (Sum.inl m) J).ncard := by
    intro U m hSub; have hAcc := (U.isAcceptableFor (Sum.inl m)).choice_eq
    rw [show J = I.firmJoinContracts hBip S.contracts T.contracts from rfl,
      I.agentMenu_firmJoinContracts_inl, ← I.agentMenu_union]
    simpa only [hAcc] using (ChoiceFunction.isCardinallyMonotone_iff_ncard _).mp
      ((I.isCardinallyMonotoneAgent_iff _).mp (hCardM m)) (I.agentMenu_mono _ hSub)
  have hLeW : ∀ (U : StableSystem I) (w : W), U.contracts ⊆ S.contracts ∪ T.contracts →
      (I.agentMenu (Sum.inr w) U.contracts).ncard ≤ (I.agentMenu (Sum.inr w) B).ncard := by
    intro U w hSub; have hAcc := (U.isAcceptableFor (Sum.inr w)).choice_eq
    rw [show B = I.workerBestContracts hBip S.contracts T.contracts from rfl,
      I.agentMenu_workerBestContracts_inr, ← I.agentMenu_union]
    simpa only [hAcc] using (ChoiceFunction.isCardinallyMonotone_iff_ncard _).mp
      ((I.isCardinallyMonotoneAgent_iff _).mp (hLinW w).isCardinallyMonotoneAgent)
      (I.agentMenu_mono _ hSub)
  have hSJ : S.contracts.ncard ≤ J.ncard := by
    rw [hBip.ncard_eq_sum_activeFirms S.contracts, hBip.ncard_eq_sum_activeFirms J]
    exact sum_le_sum_nat fun m _ ↦ hLeM S m Set.subset_union_left
  have hTJ : T.contracts.ncard ≤ J.ncard := by
    rw [hBip.ncard_eq_sum_activeFirms T.contracts, hBip.ncard_eq_sum_activeFirms J]
    exact sum_le_sum_nat fun m _ ↦ hLeM T m Set.subset_union_right
  have hSB : S.contracts.ncard ≤ B.ncard := by
    rw [hBip.ncard_eq_sum_activeWorkers S.contracts, hBip.ncard_eq_sum_activeWorkers B]
    exact sum_le_sum_nat fun w _ ↦ hLeW S w Set.subset_union_left
  have hTB : T.contracts.ncard ≤ B.ncard := by
    rw [hBip.ncard_eq_sum_activeWorkers T.contracts, hBip.ncard_eq_sum_activeWorkers B]
    exact sum_le_sum_nat fun w _ ↦ hLeW T w Set.subset_union_right
  have hSubU : J ∪ B ⊆ S.contracts ∪ T.contracts := Set.union_subset
    (I.firmJoinContracts_subset_union hBip _ _) (I.workerBestContracts_subset_union hBip _ _)
  have hSubI : J ∩ B ⊆ S.contracts ∩ T.contracts :=
    I.firmJoinContracts_inter_workerBestContracts_subset hBip S T
  have hULe := Set.ncard_le_ncard hSubU (Set.toFinite _)
  have hILe := Set.ncard_le_ncard hSubI (Set.toFinite _)
  have hIE₁ := Set.ncard_union_add_ncard_inter J B (Set.toFinite J) (Set.toFinite B)
  have hIE₂ := Set.ncard_union_add_ncard_inter S.contracts T.contracts
    (Set.toFinite _) (Set.toFinite _)
  have hSJEq : S.contracts.ncard = J.ncard := by omega
  have hSBEq : S.contracts.ncard = B.ncard := by omega
  refine ⟨fun m ↦ ?_, fun w ↦ ?_,
    Set.eq_of_subset_of_ncard_le hSubU (by omega) (Set.toFinite _),
    Set.eq_of_subset_of_ncard_le hSubI (by omega) (Set.toFinite _)⟩
  · by_cases hm : m ∈ hBip.activeFirms
    · rw [hBip.ncard_eq_sum_activeFirms S.contracts, hBip.ncard_eq_sum_activeFirms J] at hSJEq
      exact sum_eq_of_le_of_sum_eq (fun m' _ ↦ hLeM S m' Set.subset_union_left) hSJEq m hm
    · have hEmp : ∀ X : Set E, I.agentMenu (Sum.inl m) X = ∅ := fun X ↦
        Set.eq_empty_iff_forall_notMem.mpr fun ⟨e, hp⟩ _ ↦
          hm (hBip.mem_activeFirms_iff.mpr ⟨e, (hBip.participates_inl_iff.mp hp).symm⟩)
      rw [hEmp, hEmp]
  · by_cases hw : w ∈ hBip.activeWorkers
    · rw [hBip.ncard_eq_sum_activeWorkers S.contracts, hBip.ncard_eq_sum_activeWorkers B] at hSBEq
      exact sum_eq_of_le_of_sum_eq (fun w' _ ↦ hLeW S w' Set.subset_union_left) hSBEq w hw
    · have hEmp : ∀ X : Set E, I.agentMenu (Sum.inr w) X = ∅ := fun X ↦
        Set.eq_empty_iff_forall_notMem.mpr fun ⟨e, hp⟩ _ ↦
          hw (hBip.mem_activeWorkers_iff.mpr ⟨e, (hBip.participates_inr_iff.mp hp).symm⟩)
      rw [hEmp, hEmp]

/-- Partition union identity
`firmJoinContracts ∪ workerBestContracts = S.contracts ∪ T.contracts`. -/
theorem firmJoinContracts_union_workerBestContracts_eq (S T : StableSystem I) :
    I.firmJoinContracts hBip S.contracts T.contracts ∪
      I.workerBestContracts hBip S.contracts T.contracts = S.contracts ∪ T.contracts :=
  (doubleCount_equalities hBip hLinW hCardM S T).2.2.1

/-- Partition intersection identity
`firmJoinContracts ∩ workerBestContracts = S.contracts ∩ T.contracts`. -/
theorem firmJoinContracts_inter_workerBestContracts_eq (S T : StableSystem I) :
    I.firmJoinContracts hBip S.contracts T.contracts ∩
      I.workerBestContracts hBip S.contracts T.contracts = S.contracts ∩ T.contracts :=
  (doubleCount_equalities hBip hLinW hCardM S T).2.2.2

/-- For every worker `w : W`, `(firmJoinContracts S T)(w)` equals either `S(w)` or `T(w)`. -/
theorem agentMenu_firmJoinContracts_inr_eq_or (S T : StableSystem I) (w : W) :
    I.agentMenu (Sum.inr w) (I.firmJoinContracts hBip S.contracts T.contracts) =
        I.agentMenu (Sum.inr w) S.contracts ∨
      I.agentMenu (Sum.inr w) (I.firmJoinContracts hBip S.contracts T.contracts) =
        I.agentMenu (Sum.inr w) T.contracts := by
  let J := I.firmJoinContracts hBip S.contracts T.contracts
  let B := I.workerBestContracts hBip S.contracts T.contracts
  rcases doubleCount_equalities hBip hLinW hCardM S T with ⟨_, hSwB, hU, hI⟩
  have hSwB' : (I.agentMenu (Sum.inr w) S.contracts).ncard = (I.agentMenu (Sum.inr w) B).ncard :=
    hSwB w
  have hTwB' : (I.agentMenu (Sum.inr w) T.contracts).ncard = (I.agentMenu (Sum.inr w) B).ncard := by
    have h := (doubleCount_equalities hBip hLinW hCardM T S).2.1 w
    rwa [I.workerBestContracts_comm hBip T.contracts S.contracts] at h
  have hJwU : I.agentMenu (Sum.inr w) J ∪ I.agentMenu (Sum.inr w) B =
      I.agentMenu (Sum.inr w) S.contracts ∪ I.agentMenu (Sum.inr w) T.contracts := by
    rw [← I.agentMenu_union, ← I.agentMenu_union, hU]
  have hJwI : I.agentMenu (Sum.inr w) J ∩ I.agentMenu (Sum.inr w) B =
      I.agentMenu (Sum.inr w) S.contracts ∩ I.agentMenu (Sum.inr w) T.contracts := by
    rw [← I.agentMenu_inter, ← I.agentMenu_inter, hI]
  have hIE₁ := Set.ncard_union_add_ncard_inter (I.agentMenu (Sum.inr w) J)
    (I.agentMenu (Sum.inr w) B) (Set.toFinite _) (Set.toFinite _)
  have hIE₂ := Set.ncard_union_add_ncard_inter (I.agentMenu (Sum.inr w) S.contracts)
    (I.agentMenu (Sum.inr w) T.contracts) (Set.toFinite _) (Set.toFinite _)
  rw [hJwU, hJwI] at hIE₁
  have hJwCard : (I.agentMenu (Sum.inr w) J).ncard =
      (I.agentMenu (Sum.inr w) S.contracts).ncard := by omega
  rcases (I.agentMenu (Sum.inr w) S.contracts).eq_empty_or_nonempty with hSwEmpty | ⟨x, hx⟩
  · rw [hSwEmpty, Set.ncard_empty, Set.ncard_eq_zero (hs := Set.toFinite _)] at hJwCard
    exact Or.inl (hJwCard.trans hSwEmpty.symm)
  · have hSubSw := (((I.isLinearAgent_iff _).mp (hLinW w)).isAcceptable_iff_subsingleton _).mp
      ((I.isAcceptableFor_iff _ _).mp (S.isAcceptableFor (Sum.inr w)))
    have hSwSing : I.agentMenu (Sum.inr w) S.contracts = {x} :=
      Set.Subset.antisymm (fun z hz ↦ hSubSw hz hx ▸ rfl) (Set.singleton_subset_iff.mpr hx)
    rcases Set.ncard_eq_one.mp (by rw [hTwB', ← hSwB', hSwSing, Set.ncard_singleton]) with
      ⟨y, hTwSing⟩
    rcases Set.ncard_eq_one.mp (by rw [hJwCard, hSwSing, Set.ncard_singleton]) with ⟨z, hJwSing⟩
    have hzMem : z ∈ I.agentMenu (Sum.inr w) S.contracts ∪
        I.agentMenu (Sum.inr w) T.contracts := hJwU ▸ Or.inl (hJwSing ▸ Set.mem_singleton z)
    rw [hSwSing, hTwSing] at hzMem ⊢
    rcases hzMem with rfl | hyEq
    · exact Or.inl hJwSing
    · rw [Set.mem_singleton_iff.mp hyEq] at hJwSing; exact Or.inr hJwSing

end JoinStability

private theorem firmLe_firmJoinContracts_left {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    (A B : Set E) : I.FirmLe A (I.firmJoinContracts hBip A B) := by
  rw [Problem.firmLe_iff]; intro m
  rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmJoinContracts_inl,
    (I.isPlott _).apply_union_right, Set.union_eq_self_of_subset_left Set.subset_union_left]

private theorem firmLe_firmJoinContracts_right {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    (A B : Set E) : I.FirmLe B (I.firmJoinContracts hBip A B) := by
  rw [Problem.firmLe_iff]; intro m
  rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmJoinContracts_inl,
    (I.isPlott _).apply_union_right, Set.union_eq_self_of_subset_left Set.subset_union_right]

/-- For stable systems `S` and `T`, `firmJoinContracts` is stable in `I`. -/
theorem isStable_firmJoinContracts [Finite E] {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m)) (S T : StableSystem I) :
    I.IsStable (I.firmJoinContracts hBip S.contracts T.contracts) := by
  let J := I.firmJoinContracts hBip S.contracts T.contracts
  have hLeS : I.FirmLe S.contracts J := firmLe_firmJoinContracts_left hBip _ _
  have hLeT : I.FirmLe T.contracts J := firmLe_firmJoinContracts_right hBip _ _
  rw [Problem.isStable_iff]; refine ⟨fun a ↦ ?_, fun e hBlock ↦ ?_⟩
  · cases a with
    | inl m =>
      rw [Problem.isAcceptableFor_iff, I.agentMenu_firmJoinContracts_inl]
      exact (I.isPlott _).isAcceptable_apply _
    | inr w =>
      rw [Problem.isAcceptableFor_iff]
      rcases I.agentMenu_firmJoinContracts_inr_eq_or hBip hLinW hCardM S T w with hEq | hEq <;>
        rw [hEq]
      · exact (I.isAcceptableFor_iff _ _).mp (S.isAcceptableFor (Sum.inr w))
      · exact (I.isAcceptableFor_iff _ _).mp (T.isAcceptableFor (Sum.inr w))
  · rcases (hBip.isBlocking_iff J e).mp hBlock with ⟨heNotJ, hDesMJ, hDesWJ⟩
    have hRefute : ∀ U : StableSystem I, I.FirmLe U.contracts J →
        I.agentMenu (Sum.inr (hBip.worker e)) J =
          I.agentMenu (Sum.inr (hBip.worker e)) U.contracts → False := fun U hLeU hEq ↦ by
      have hDesMU := ((I.firmLe_iff _ _).mp hLeU (hBip.firm e)).isDesirableFor_of_notMem
        heNotJ hDesMJ
      have heNotU : e ∉ U.contracts := fun heU ↦ heNotJ ((I.mem_agentMenu_iff _ J
        ⟨e, hBip.participates_worker e⟩).mp (hEq.symm ▸ (I.mem_agentMenu_iff _ _ _).mpr heU))
      have hDesWU : I.IsDesirableFor (Sum.inr (hBip.worker e)) U.contracts e
          (hBip.participates_worker e) := by
        rw [Problem.isDesirableFor_iff] at hDesWJ ⊢; rwa [← hEq]
      exact U.not_isBlocking e ((hBip.isBlocking_iff _ e).mpr ⟨heNotU, hDesMU, hDesWU⟩)
    exact (I.agentMenu_firmJoinContracts_inr_eq_or hBip hLinW hCardM S T (hBip.worker e)).elim
      (hRefute S hLeS) (hRefute T hLeT)

private theorem firmReject_mono (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) :
    Monotone (fun X : Set E ↦ X \ I.firmChoiceContracts hBip X) :=
  fun _ _ hSub e ⟨heX₁, heNotC₁⟩ ↦ ⟨hSub heX₁, fun heC₂ ↦
    ((I.isSubstitutable (Sum.inl (hBip.firm e))).diff_mono (I.agentMenu_mono _ hSub)
      ⟨(I.mem_agentMenu_iff _ _ ⟨e, hBip.participates_firm e⟩).mpr heX₁, heNotC₁⟩).2 heC₂⟩

private theorem workerReject_mono (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) :
    Monotone (fun Y : Set E ↦ Y \ I.workerChoiceContracts hBip Y) :=
  fun _ _ hSub e ⟨heY₁, heNotC₁⟩ ↦ ⟨hSub heY₁, fun heC₂ ↦
    ((I.isSubstitutable (Sum.inr (hBip.worker e))).diff_mono (I.agentMenu_mono _ hSub)
      ⟨(I.mem_agentMenu_iff _ _ ⟨e, hBip.participates_worker e⟩).mpr heY₁, heNotC₁⟩).2 heC₂⟩

/-- Fleiner's monotone operator `X ↦ E \ R_W(E \ R_M(X))` on `Set E`, where `R_M(X) = X \ C_M(X)`
and `R_W(Y) = Y \ C_W(Y)`. -/
def fleinerOperator (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) : Set E →o Set E where
  toFun X :=
    let Y := Set.univ \ (X \ I.firmChoiceContracts hBip X)
    Set.univ \ (Y \ I.workerChoiceContracts hBip Y)
  monotone' _ _ hSub := Set.sdiff_subset_sdiff_right
    (I.workerReject_mono hBip (Set.sdiff_subset_sdiff_right (I.firmReject_mono hBip hSub)))

/-- Every fixed point `X` of `fleinerOperator` yields a stable contract system `C_M(X)`. -/
theorem isStable_firmChoiceContracts_of_fleinerOperator_eq {I : Problem (M ⊕ W) E}
    (hBip : I.IsBipartite) {X : Set E} (hFix : I.fleinerOperator hBip X = X) :
    I.IsStable (I.firmChoiceContracts hBip X) := by
  let S := I.firmChoiceContracts hBip X
  let Y := Set.univ \ (X \ S)
  have hSubSX : S ⊆ X := fun _ he ↦ (I.mem_agentMenu_iff _ _ _).mp ((I.choice _).apply_subset _ he)
  have hSubWY : I.workerChoiceContracts hBip Y ⊆ Y :=
    fun _ he ↦ (I.mem_agentMenu_iff _ _ _).mp ((I.choice _).apply_subset _ he)
  have hFixEq : Set.univ \ (Y \ I.workerChoiceContracts hBip Y) = X := hFix
  have hSEqW : S = I.workerChoiceContracts hBip Y := by
    ext e; refine ⟨fun heS ↦ by_contra fun hNotW ↦ ?_, fun heW ↦ by_contra fun hNotS ↦ ?_⟩
    · exact (hFixEq.symm ▸ hSubSX heS).2 ⟨⟨trivial, fun ⟨_, hNot⟩ ↦ hNot heS⟩, hNotW⟩
    · exact (hSubWY heW).2 ⟨hFixEq ▸ ⟨trivial, fun ⟨_, hNotW⟩ ↦ hNotW heW⟩, hNotS⟩
  have hMemOfDes : ∀ {e : E} (a : M ⊕ W) (ha : I.participates a e) {Z : Set E}, S ⊆ Z → e ∈ Z →
      I.agentMenu a S = I.choice a (I.agentMenu a Z) → I.IsDesirableFor a S e ha → e ∈ S :=
    fun {e} a ha {Z} hSZ heZ hMenuEq hDes ↦ by
      have hCons := (ChoiceFunction.isConsistent_iff _).mp (I.isConsistent a)
        (hMenuEq ▸ I.agentMenu_mono a Set.subset_union_left)
        (I.agentMenu_mono a (Set.union_subset hSZ (Set.singleton_subset_iff.mpr heZ)))
      have hd := (ChoiceFunction.isDesirable_iff _ _ _).mp ((I.isDesirableFor_iff _ _ _ _).mp hDes)
      rw [← I.agentMenu_union_singleton_of_participates ha] at hd
      have hd' : ⟨e, ha⟩ ∈ I.agentMenu a S := by rw [hMenuEq, ← hCons]; exact hd
      exact (I.mem_agentMenu_iff a S ⟨e, ha⟩).mp hd'
  rw [Problem.isStable_iff]; refine ⟨fun a ↦ ?_, fun e hBlock ↦ ?_⟩
  · cases a with
    | inl m =>
      rw [Problem.isAcceptableFor_iff, I.agentMenu_firmChoiceContracts_inl hBip X]
      exact (I.isPlott _).isAcceptable_apply _
    | inr w =>
      rw [Problem.isAcceptableFor_iff, show I.firmChoiceContracts hBip X = S from rfl, hSEqW,
        I.agentMenu_workerChoiceContracts_inr hBip Y]
      exact (I.isPlott _).isAcceptable_apply _
  · rcases (hBip.isBlocking_iff S e).mp hBlock with ⟨heNotS, hDesM, hDesW⟩
    by_cases heX : e ∈ X
    · exact heNotS (hMemOfDes _ _ hSubSX heX (I.agentMenu_firmChoiceContracts_inl hBip X _) hDesM)
    · exact heNotS (hMemOfDes _ _ (hSEqW ▸ hSubWY) (⟨trivial, fun ⟨hX, _⟩ ↦ heX hX⟩ : e ∈ Y)
        (by rw [hSEqW, I.agentMenu_workerChoiceContracts_inr hBip Y (hBip.worker e)]) hDesW)

/-- Inclusion `X₁ ⊆ X₂` induces `FirmLe` on `firmChoiceContracts`. -/
theorem firmLe_firmChoiceContracts_of_subset {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    {X₁ X₂ : Set E} (hSub : X₁ ⊆ X₂) :
    I.FirmLe (I.firmChoiceContracts hBip X₁) (I.firmChoiceContracts hBip X₂) := by
  rw [Problem.firmLe_iff]; intro m
  rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmChoiceContracts_inl hBip,
    I.agentMenu_firmChoiceContracts_inl hBip, (I.isPlott _).apply_union_left,
    (I.isPlott _).apply_union_right, Set.union_eq_self_of_subset_left (I.agentMenu_mono _ hSub)]

private theorem exists_fleinerFixedPoint_of_stable {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    (T : StableSystem I) :
    ∃ X : Set E, I.fleinerOperator hBip X = X ∧ I.firmChoiceContracts hBip X = T.contracts := by
  classical
  let X : Set E := {e : E | e ∈ T.contracts ∨
    ¬ I.IsDesirableFor (Sum.inl (hBip.firm e)) T.contracts e (hBip.participates_firm e)}
  have hTX : T.contracts ⊆ X := fun _ he ↦ Or.inl he
  have hDesSub : ∀ (a : M ⊕ W) {Z : Set E} (hTZ : T.contracts ⊆ Z) {e : E}
      (ha : I.participates a e), e ∈ Z → ⟨e, ha⟩ ∈ I.choice a (I.agentMenu a Z) →
      I.IsDesirableFor a T.contracts e ha := fun a {Z} hTZ {e} ha heZ heC ↦ by
    rw [Problem.isDesirableFor_iff, ChoiceFunction.isDesirable_iff,
      ← I.agentMenu_union_singleton_of_participates ha]
    exact (ChoiceFunction.isSubstitutable_iff _).mp (I.isSubstitutable a)
      (I.agentMenu_mono a (Set.union_subset hTZ (Set.singleton_subset_iff.mpr heZ)))
      ⟨heC, (I.mem_agentMenu_iff _ _ _).mpr (Or.inr rfl)⟩
  have hMenuM : ∀ m : M, I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) X) =
      I.agentMenu (Sum.inl m) T.contracts := fun m ↦ by
    refine ((ChoiceFunction.isConsistent_iff _).mp (I.isConsistent (Sum.inl m)) ?_
      (I.agentMenu_mono _ hTX)).symm.trans (T.isAcceptableFor (Sum.inl m)).choice_eq
    rintro ⟨e, hm⟩ heC; have hmEq := hBip.participates_inl_iff.mp hm; subst hmEq
    have heX : e ∈ X := (I.mem_agentMenu_iff _ _ _).mp ((I.choice _).apply_subset _ heC)
    exact heX.elim (fun heT ↦ (I.mem_agentMenu_iff _ _ _).mpr heT)
      fun hNotDes ↦ False.elim (hNotDes (hDesSub _ hTX _ heX heC))
  have hCM : I.firmChoiceContracts hBip X = T.contracts := by
    ext e; change ⟨e, _⟩ ∈ I.choice _ _ ↔ e ∈ T.contracts; rw [hMenuM, Frame.mem_agentMenu_iff]
  let Y : Set E := Set.univ \ (X \ T.contracts)
  have hMemY : ∀ e : E, e ∈ Y ↔ e ∈ T.contracts ∨
      I.IsDesirableFor (Sum.inl (hBip.firm e)) T.contracts e (hBip.participates_firm e) := fun e ↦
    ⟨fun heY ↦ if heT : e ∈ T.contracts then Or.inl heT
      else Or.inr (by_contra fun hNotDes ↦ heY.2 ⟨Or.inr hNotDes, heT⟩),
    fun h ↦ h.elim (fun heT ↦ ⟨trivial, fun ⟨_, hNotT⟩ ↦ hNotT heT⟩)
      fun hDes ↦ ⟨trivial, fun ⟨hX, hNotT⟩ ↦ hX.elim hNotT fun hNotDes ↦ hNotDes hDes⟩⟩
  have hTY : T.contracts ⊆ Y := fun e he ↦ (hMemY e).mpr (Or.inl he)
  have hMenuW : ∀ w : W, I.choice (Sum.inr w) (I.agentMenu (Sum.inr w) Y) =
      I.agentMenu (Sum.inr w) T.contracts := fun w ↦ by
    refine ((ChoiceFunction.isConsistent_iff _).mp (I.isConsistent (Sum.inr w)) ?_
      (I.agentMenu_mono _ hTY)).symm.trans (T.isAcceptableFor (Sum.inr w)).choice_eq
    rintro ⟨e, hw⟩ heC; have hwEq := hBip.participates_inr_iff.mp hw; subst hwEq
    have heY : e ∈ Y := (I.mem_agentMenu_iff _ _ _).mp ((I.choice _).apply_subset _ heC)
    exact ((hMemY e).mp heY).elim (fun heT ↦ (I.mem_agentMenu_iff _ _ _).mpr heT)
      fun hDesM ↦ by_contra fun hNot ↦ T.not_isBlocking e ((hBip.isBlocking_iff _ e).mpr
        ⟨fun heT ↦ hNot ((I.mem_agentMenu_iff _ _ _).mpr heT), hDesM, hDesSub _ hTY _ heY heC⟩)
  have hCW : I.workerChoiceContracts hBip Y = T.contracts := by
    ext e; change ⟨e, _⟩ ∈ I.choice _ _ ↔ e ∈ T.contracts; rw [hMenuW, Frame.mem_agentMenu_iff]
  refine ⟨X, ?_, hCM⟩
  change Set.univ \ ((Set.univ \ (X \ I.firmChoiceContracts hBip X)) \
    I.workerChoiceContracts hBip (Set.univ \ (X \ I.firmChoiceContracts hBip X))) = X
  rw [hCM, show Set.univ \ (X \ T.contracts) = Y from rfl, hCW]
  ext e; refine ⟨fun he ↦ if heT : e ∈ T.contracts then Or.inl heT
    else Or.inr fun hDes ↦ he.2 ⟨(hMemY e).mpr (Or.inr hDes), heT⟩, ?_⟩
  rintro (heT | hNotDes)
  · exact ⟨trivial, fun ⟨_, hNotT⟩ ↦ hNotT heT⟩
  · exact ⟨trivial, fun ⟨heY, heNotT⟩ ↦ ((hMemY e).mp heY).elim heNotT hNotDes⟩

end Problem

namespace StableSystem

variable {M W E : Type*}

/-- Minimum stable system (worker-optimal / firm-pessimal) of any bipartite Plott problem via the
least fixed point of `fleinerOperator`. -/
@[expose, instance_reducible]
noncomputable def orderBotOfBipartite {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite) :
    OrderBot (StableSystem I) where
  bot := ⟨I.firmChoiceContracts hBip (OrderHom.lfp (I.fleinerOperator hBip)), by
    exact I.isStable_firmChoiceContracts_of_fleinerOperator_eq hBip
      (OrderHom.map_lfp (I.fleinerOperator hBip))⟩
  bot_le := by
    intro T; rcases Problem.exists_fleinerFixedPoint_of_stable hBip T with ⟨X, hFix, hCM⟩
    rw [StableSystem.le_iff, ← hCM]
    exact I.firmLe_firmChoiceContracts_of_subset hBip
      (OrderHom.lfp_le (I.fleinerOperator hBip) hFix.le)

/-- Maximum stable system (firm-optimal / worker-pessimal) of any bipartite Plott problem via the
greatest fixed point of `fleinerOperator`. -/
@[expose, instance_reducible]
noncomputable def orderTopOfBipartite {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite) :
    OrderTop (StableSystem I) where
  top := ⟨I.firmChoiceContracts hBip (OrderHom.gfp (I.fleinerOperator hBip)), by
    exact I.isStable_firmChoiceContracts_of_fleinerOperator_eq hBip
      (OrderHom.map_gfp (I.fleinerOperator hBip))⟩
  le_top := by
    intro T; rcases Problem.exists_fleinerFixedPoint_of_stable hBip T with ⟨X, hFix, hCM⟩
    rw [StableSystem.le_iff, ← hCM]
    exact I.firmLe_firmChoiceContracts_of_subset hBip
      (OrderHom.le_gfp (I.fleinerOperator hBip) hFix.ge)

/-- Bounded-order structure on `StableSystem I` for any bipartite Plott problem. -/
@[expose, instance_reducible]
noncomputable def boundedOrderOfBipartite {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite) :
    BoundedOrder (StableSystem I) :=
  { orderBotOfBipartite hBip, orderTopOfBipartite hBip with }

section FiniteBipartiteLattice

variable [Finite E] {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
  (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
  (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
include hBip hLinW hCardM

/-- Rural Hospitals firm cardinality invariance: every firm signs the same number of contracts in
any two stable systems `S` and `T`. -/
theorem ncard_agentMenu_inl_eq (S T : StableSystem I) (m : M) :
    (I.agentMenu (Sum.inl m) S.contracts).ncard = (I.agentMenu (Sum.inl m) T.contracts).ncard := by
  have h₁ := (Problem.doubleCount_equalities hBip hLinW hCardM S T).1 m
  have h₂ := (Problem.doubleCount_equalities hBip hLinW hCardM T S).1 m
  rw [I.firmJoinContracts_comm hBip T.contracts S.contracts, ← h₁] at h₂; exact h₂.symm

/-- Rural Hospitals worker cardinality invariance: every worker signs the same number of contracts
in any two stable systems `S` and `T`. -/
theorem ncard_agentMenu_inr_eq (S T : StableSystem I) (w : W) :
    (I.agentMenu (Sum.inr w) S.contracts).ncard = (I.agentMenu (Sum.inr w) T.contracts).ncard := by
  have h₁ := (Problem.doubleCount_equalities hBip hLinW hCardM S T).2.1 w
  have h₂ := (Problem.doubleCount_equalities hBip hLinW hCardM T S).2.1 w
  rw [I.workerBestContracts_comm hBip T.contracts S.contracts, ← h₁] at h₂; exact h₂.symm

/-- Rural Hospitals unmatched-worker invariance: the set of workers left without contracts (`∅`
menu) is identical across all stable systems. -/
theorem agentMenu_inr_eq_empty_iff (S T : StableSystem I) (w : W) :
    I.agentMenu (Sum.inr w) S.contracts = ∅ ↔ I.agentMenu (Sum.inr w) T.contracts = ∅ := by
  rw [← Set.ncard_eq_zero (hs := Set.toFinite _), ← Set.ncard_eq_zero (hs := Set.toFinite _),
    ncard_agentMenu_inr_eq hBip hLinW hCardM S T w]

/-- Explicit Alkan–Fleiner join-semilattice on `StableSystem I` for a finite bipartite problem with
linear workers and cardinally monotone firms, extending `partialOrderOfWorkersNonInteracting`
definitionally. -/
@[expose, instance_reducible]
noncomputable def semilatticeSupOfBipartite : SemilatticeSup (StableSystem I) :=
  { partialOrderOfWorkersNonInteracting hBip.workersNonInteracting with
    sup S T := ⟨I.firmJoinContracts hBip S.contracts T.contracts, by
      exact I.isStable_firmJoinContracts hBip hLinW hCardM S T⟩
    le_sup_left := by intro S T; exact Problem.firmLe_firmJoinContracts_left hBip _ _
    le_sup_right := by intro S T; exact Problem.firmLe_firmJoinContracts_right hBip _ _
    sup_le := by
      intro S T U hSU hTU
      rw [StableSystem.le_iff, Problem.firmLe_iff] at hSU hTU ⊢; intro m
      have hSUm := (I.isConsistent (Sum.inl m)).apply_union_eq_of_blairLe
        ((I.agentLe_iff _ _ _).mp (hSU m))
      have hTUm := (I.isConsistent (Sum.inl m)).apply_union_eq_of_blairLe
        ((I.agentLe_iff _ _ _).mp (hTU m))
      rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmJoinContracts_inl,
        (I.isPlott _).apply_union_left, Set.union_assoc, ← (I.isPlott _).apply_union_right,
        hTUm, (U.isAcceptableFor (Sum.inl m)).choice_eq, hSUm]
      exact (I.choice (Sum.inl m)).apply_subset _ }

/-- Underlying contract set of the join in `semilatticeSupOfBipartite`. -/
@[simp, grind =] theorem contracts_sup (S T : StableSystem I) :
    ((semilatticeSupOfBipartite hBip hLinW hCardM).sup S T).contracts =
      I.firmJoinContracts hBip S.contracts T.contracts := by rfl

/-- Explicit Alkan–Fleiner firm-join formula `(S ⊔ T)(m) = C_m(S(m) ∪ T(m))`. -/
@[grind =] theorem agentMenu_sup_inl (S T : StableSystem I) (m : M) :
    I.agentMenu (Sum.inl m)
        ((semilatticeSupOfBipartite hBip hLinW hCardM).sup S T).contracts =
      I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) S.contracts ∪
        I.agentMenu (Sum.inl m) T.contracts) :=
  I.agentMenu_firmJoinContracts_inl hBip S.contracts T.contracts m

/-- Lattice structure on `StableSystem I` for a finite bipartite problem with linear workers and
cardinally monotone firms, extending `semilatticeSupOfBipartite` definitionally. -/
@[instance_reducible]
noncomputable def latticeOfBipartite : Lattice (StableSystem I) :=
  let supI := semilatticeSupOfBipartite hBip hLinW hCardM
  let botI := orderBotOfBipartite hBip
  let low (S T : StableSystem I) := (Set.toFinite {U : StableSystem I | U ≤ S ∧ U ≤ T}).toFinset
  { supI with
    inf S T := @Finset.sup _ _ supI botI (low S T) id
    inf_le_left S T := @Finset.sup_le _ _ supI botI (low S T) id S
      fun _ hU ↦ ((Set.Finite.mem_toFinset _).mp hU).1
    inf_le_right S T := @Finset.sup_le _ _ supI botI (low S T) id T
      fun _ hU ↦ ((Set.Finite.mem_toFinset _).mp hU).2
    le_inf U S T hUS hUT := @Finset.le_sup _ _ supI botI (low S T) id U
      ((Set.Finite.mem_toFinset _).mpr ⟨hUS, hUT⟩) }

/-- `semilatticeSupOfBipartite` extends `partialOrderOfWorkersNonInteracting` definitionally. -/
theorem toPartialOrder_semilatticeSupOfBipartite :
    (semilatticeSupOfBipartite hBip hLinW hCardM).toPartialOrder =
      partialOrderOfWorkersNonInteracting hBip.workersNonInteracting := by rfl

/-- `latticeOfBipartite` extends `semilatticeSupOfBipartite` definitionally. -/
theorem toSemilatticeSup_latticeOfBipartite :
    (latticeOfBipartite hBip hLinW hCardM).toSemilatticeSup =
      semilatticeSupOfBipartite hBip hLinW hCardM := by rfl

end FiniteBipartiteLattice

end StableSystem

end BipartiteLattice

end Papers.arxiv_2401_00748
