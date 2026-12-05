module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Skew circuits and
   circumference in a binary matroid", arXiv:2406.13861, https://arxiv.org/abs/2406.13861.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Papers.arxiv_2406_13861.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.TautoSet

/-!
# Minor Reduction, Non-Circuit Cycle Splitting, and Hypergraph Ramsey Dichotomy

This module formalizes Section 3 and the hypergraph Ramsey reduction at the opening of Section 4
of Sean McGuinness, *Skew circuits and circumference in a binary matroid* (`arXiv:2406.13861`).
Starting from Tutte's linking lemma, nested linking, and spanning-minor linkage reduction, it
constructs a `ReducedChordSystem` minor preserving Tutte linkage for any pair of disjoint skew
circuits in a finite binary matroid, establishes symmetry and chord-deletion subsystem operations,
proves the non-circuit partition relations for $D_I \triangle C_j$ and
$D_I \triangle C_1 \triangle C_2$, and derives the two-step uniform hypergraph Ramsey dichotomy
between **Scenario S1** and a large subsystem where no $k$-chord sum forms a circuit with $C_1$.

## Main declarations

- Linking reductions: `lemma_tutte_linking`, `lemma_nested_linking`,
  `lemma_spanning_minor_linkage`, `delete_closure_diff_linkage_eq`.
- Rank, Tutte connectivity, linkage, and circumference lifting on `ReducedChordSystem`:
  `ReducedChordSystem.spanning_circuits`, `ReducedChordSystem.rk_C₁_union_eq`,
  `ReducedChordSystem.rk_C₂_union_eq`, `ReducedChordSystem.tutteConn_eq`,
  `ReducedChordSystem.linkage_eq`, `ReducedChordSystem.circumference_bound_of_scenarioS1`,
  `ReducedChordSystem.circumference_bound_of_scenarioS2`, and `exists_reducedChordSystem`.
- Symmetry, deletion subsystems, and chord replacement on `ReducedChordSystem`:
  `ScenarioS1.symm`, `ScenarioS1.mono`, `ScenarioS2.symm`, `ScenarioS2.mono`,
  `ReducedChordSystem.swapCircuits`, `ReducedChordSystem.subminor`,
  `ReducedChordSystem.replaceAllChords`, `ReducedChordSystem.replaceChord`.
- Non-empty intersections and non-circuit cycle partitions: `obs_noempty`,
  `lemma_noncircuit_C₁`, `lemma_noncircuit_C₂`, `lemma_noncircuit_C₁_C₂`.
- Hypergraph Ramsey theorem and dichotomy: `theorem_hypergraph_ramsey`,
  `lemma_ramsey_both_circuits`, `ramseyDichotomyBound`,
  `exists_scenarioS1_or_noncircuit_subsystem`.

## Source correspondence

In `CircuitIntersectSubmit4.tex` (`arXiv:2406.13861`):

- `\label{lem1}` (lines 403–406): `lemma_tutte_linking`.
- `\label{lem2}` (lines 410–413): `lemma_nested_linking`.
- `\label{lem4}` (lines 418–428): `lemma_spanning_minor_linkage`.
- Subsection 3.1 closure deletion (lines 436–440): `delete_closure_diff_linkage_eq`.
- `\label{obs-onlycirc}` (lines 446–454): `ReducedChordSystem.rk_C₁_union_eq`,
  `ReducedChordSystem.rk_C₂_union_eq`.
- `\label{obs-X=t}` (lines 456–466): `ReducedChordSystem.tutteConn_eq`,
  `ReducedChordSystem.linkage_eq`.
- Subsections 3.1–3.2 minor construction (lines 435–478): `exists_reducedChordSystem`,
  `ReducedChordSystem.spanning_circuits`,
  `ReducedChordSystem.circumference_bound_of_scenarioS1`,
  `ReducedChordSystem.circumference_bound_of_scenarioS2`.
- `\label{obs-noempty}` (lines 481–483): `obs_noempty`.
- `\label{lem-useful2}` (lines 514–557): `lemma_noncircuit_C₁`, `lemma_noncircuit_C₂`,
  `lemma_noncircuit_C₁_C₂`.
- `\label{the-Ram}` (lines 564–567): `theorem_hypergraph_ramsey`.
- `\label{obs5}` (lines 571–581) and Section 4 reduction (lines 569, 583–584):
  `lemma_ramsey_both_circuits`, `ramseyDichotomyBound`,
  `exists_scenarioS1_or_noncircuit_subsystem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_13861

open Set Matroid PaperLib.Matroid

/-! ### 1. Linking Lemmas -/

section LinkingLemmas

variable {α : Type*}

/-- Tutte's linking lemma in minor-preserving form: for disjoint subsets `X, Y ⊆ M.E` of a finite
matroid `M`, there exists a minor `N ≤m M` on ground set `X ∪ Y` preserving `M ↾ X`, `M ↾ Y`, and
achieving `N.localConn X Y = N.linkage X Y = M.linkage X Y`. -/
theorem lemma_tutte_linking {M : Matroid α} [M.Finite] {X Y : Set α}
    (hX : X ⊆ M.E) (hY : Y ⊆ M.E) (hdj : Disjoint X Y) :
    ∃ N : Matroid α, N ≤m M ∧ N.E = X ∪ Y ∧ N.localConn X Y = M.linkage X Y ∧
      N.linkage X Y = M.linkage X Y ∧ N ↾ X = M ↾ X ∧ N ↾ Y = M ↾ Y :=
  PaperLib.Matroid.exists_isMinor_linkage_eq hX hY hdj

/-- Geelen–Nelson–Walsh nested linking lemma: for `1 ≤ m`, `X ⊆ M.E`, and a monotone chain
`Y : Fin m → Set α` inside `M.E \ X`, there exists a minor `N ≤m M` on ground set
`X ∪ Y ⟨m - 1, _⟩` preserving every linkage `M.linkage X (Y i)` as well as `M ↾ X` and
`M ↾ Y ⟨0, hm⟩`. -/
theorem lemma_nested_linking {M : Matroid α} [M.Finite] {m : ℕ} (hm : 1 ≤ m)
    {X : Set α} (hX : X ⊆ M.E) {Y : Fin m → Set α} (hYmono : Monotone Y)
    (hYsub : ∀ i, Y i ⊆ M.E \ X) :
    ∃ N : Matroid α, N ≤m M ∧ N.E = X ∪ Y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
      (∀ i, N.linkage X (Y i) = M.linkage X (Y i)) ∧
      N ↾ X = M ↾ X ∧ N ↾ Y ⟨0, hm⟩ = M ↾ Y ⟨0, hm⟩ :=
  PaperLib.Matroid.exists_isMinor_linkage_eq_chain hm hX hYmono hYsub

/-- Spanning-minor linkage reduction: for disjoint subsets `X, Y ⊆ M.E` of a finite matroid `M`,
there exists a minor `N ≤m M` spanned by `X ∪ Y` that preserves `M.localConn X Y`,
`M.linkage X Y`, `M ↾ X`, and `M ↾ Y`. -/
theorem lemma_spanning_minor_linkage {M : Matroid α} [M.Finite] {X Y : Set α}
    (hX : X ⊆ M.E) (hY : Y ⊆ M.E) (hdj : Disjoint X Y) :
    ∃ N : Matroid α, N ≤m M ∧ X ∪ Y ⊆ N.E ∧ N.Spanning (X ∪ Y) ∧
      N.localConn X Y = M.localConn X Y ∧ N.linkage X Y = M.linkage X Y ∧
      N ↾ X = M ↾ X ∧ N ↾ Y = M ↾ Y :=
  PaperLib.Matroid.exists_isMinor_spanning_linkage_eq hX hY hdj

end LinkingLemmas

/-! ### 2. Scenario Monotonicity, Symmetry, and Deletion Lifting -/

section ScenarioAPI

variable {α : Type*}

/-- Symmetry of `ScenarioS1` under swapping `C₁` and `C₂`. -/
theorem ScenarioS1.symm {M : Matroid α} {C₁ C₂ : Set α} {k : ℕ}
    (h : ScenarioS1 M C₁ C₂ k) : ScenarioS1 M C₂ C₁ k := by
  rw [scenarioS1_iff] at h ⊢
  obtain ⟨C, hC, hK₁, hK₂, hk⟩ := h
  exact ⟨C, hC, hK₂, hK₁, union_comm C₁ C₂ ▸ hk⟩

/-- Downward monotonicity of `ScenarioS1` in the slack parameter `k`. -/
theorem ScenarioS1.mono {M : Matroid α} {C₁ C₂ : Set α} {k k' : ℕ}
    (hle : k' ≤ k) (h : ScenarioS1 M C₁ C₂ k) : ScenarioS1 M C₁ C₂ k' := by
  rw [scenarioS1_iff] at h ⊢
  obtain ⟨C, hC, hK₁, hK₂, hk⟩ := h
  exact ⟨C, hC, hK₁, hK₂, hle.trans hk⟩

/-- Symmetry of `ScenarioS2` under swapping `C₁` and `C₂`. -/
theorem ScenarioS2.symm {M : Matroid α} {C₁ C₂ : Set α} {k : ℕ}
    (h : ScenarioS2 M C₁ C₂ k) : ScenarioS2 M C₂ C₁ k := by
  rw [scenarioS2_iff] at h ⊢
  obtain ⟨C₁', C₂', hdj, hC₁', hC₂', hK₁, hK₂, hk⟩ := h
  exact ⟨C₁', C₂', hdj, hC₁', hC₂', symmDiff_comm C₁ C₂ ▸ hK₁,
    symmDiff_comm C₁ C₂ ▸ hK₂, union_comm C₁ C₂ ▸ hk⟩

/-- Downward monotonicity of `ScenarioS2` in the slack parameter `k`. -/
theorem ScenarioS2.mono {M : Matroid α} {C₁ C₂ : Set α} {k k' : ℕ}
    (hle : k' ≤ k) (h : ScenarioS2 M C₁ C₂ k) : ScenarioS2 M C₁ C₂ k' := by
  rw [scenarioS2_iff] at h ⊢
  obtain ⟨C₁', C₂', hdj, hC₁', hC₂', hK₁, hK₂, hk⟩ := h
  exact ⟨C₁', C₂', hdj, hC₁', hC₂', hK₁, hK₂, hle.trans hk⟩

private lemma isCycle_of_delete {M : Matroid α} {D C : Set α}
    (hC : (M ＼ D).IsCycle C) : M.IsCycle C := by
  obtain ⟨𝒞, hdisj, hcirc, rfl⟩ := Matroid.isCycle_iff.mp hC
  exact ⟨𝒞, hdisj, fun K hK ↦ (delete_isCircuit_iff.mp (hcirc K hK)).1, rfl⟩

private lemma scenarioS1_of_delete {M : Matroid α} {D C₁ C₂ : Set α} {k : ℕ}
    (h : ScenarioS1 (M ＼ D) C₁ C₂ k) : ScenarioS1 M C₁ C₂ k := by
  rw [scenarioS1_iff] at h ⊢
  obtain ⟨C, hC, hK₁, hK₂, hk⟩ := h
  exact ⟨C, isCycle_of_delete hC, (delete_isCircuit_iff.mp hK₁).1,
    (delete_isCircuit_iff.mp hK₂).1, hk⟩

private lemma scenarioS2_of_delete {M : Matroid α} {D C₁ C₂ : Set α} {k : ℕ}
    (h : ScenarioS2 (M ＼ D) C₁ C₂ k) : ScenarioS2 M C₁ C₂ k := by
  rw [scenarioS2_iff] at h ⊢
  obtain ⟨C₁', C₂', hdj, hC₁', hC₂', hK₁, hK₂, hk⟩ := h
  exact ⟨C₁', C₂', hdj, isCycle_of_delete hC₁', isCycle_of_delete hC₂',
    (delete_isCircuit_iff.mp hK₁).1, (delete_isCircuit_iff.mp hK₂).1, hk⟩

end ScenarioAPI

/-! ### 3. Minor Reduction and Rank/Linkage Formulas on `ReducedChordSystem` -/

section MinorReduction

variable {α : Type*}

/-- Deleting an element `e ∈ M.closure C₁ \ (C₁ ∪ C₂)` outside `C₁ ∪ C₂` preserves Tutte linkage
`M.linkage C₁ C₂`: `(M ＼ {e}).rank = M.rank`, and extending any separating partition `(A, B)` of
`M ＼ {e}` to `(insert e A, B)` in `M` preserves `rk (insert e A) = rk A`. -/
theorem delete_closure_diff_linkage_eq {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} {e : α} (hC₁ : C₁ ⊆ M.E) (hdj : Disjoint C₁ C₂)
    (he : e ∈ M.closure C₁ \ (C₁ ∪ C₂)) :
    (M ＼ {e}).linkage C₁ C₂ = M.linkage C₁ C₂ := by
  have heE : e ∈ M.E := M.closure_subset_ground C₁ he.1
  have heC₁ : e ∉ C₁ := fun h ↦ he.2 (Or.inl h)
  have heC₂ : e ∉ C₂ := fun h ↦ he.2 (Or.inr h)
  have hnc : ¬ M.IsColoop e := fun hc ↦ heC₁ (hc.mem_of_mem_closure he.1)
  have hrank : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hnc
  apply le_antisymm
  · obtain ⟨A₀, hC₁A₀, hA₀C₂, hEq₀⟩ := exists_tutteConn_eq_linkage hC₁ hdj
    let A := A₀ \ {e}
    have hC₁A : C₁ ⊆ A := subset_sdiff.mpr ⟨hC₁A₀, disjoint_singleton_right.mpr heC₁⟩
    have hAC₂ : A ⊆ (M ＼ {e}).E \ C₂ := by
      rw [delete_ground]
      exact fun x ⟨hxA₀, hxe⟩ ↦ ⟨⟨(hA₀C₂ hxA₀).1, hxe⟩, (hA₀C₂ hxA₀).2⟩
    refine (linkage_le_tutteConn hC₁A hAC₂).trans (hEq₀ ▸ ?_)
    have h1 := (M ＼ {e}).tutteConn_add_rank A
    have h2 := M.tutteConn_add_rank A₀
    have hrk1 : (M ＼ {e}).rk A ≤ M.rk A₀ := by
      rw [delete_rk_eq]
      exact M.rk_mono (sdiff_subset.trans sdiff_subset)
    have hrk2 : (M ＼ {e}).rk ((M ＼ {e}).E \ A) ≤ M.rk (M.E \ A₀) := by
      rw [delete_rk_eq, delete_ground]
      refine M.rk_mono ?_
      intro x ⟨⟨⟨hxE, _⟩, hxA⟩, hxe⟩
      exact ⟨hxE, fun hxA₀ ↦ hxA ⟨hxA₀, hxe⟩⟩
    omega
  · have hC₁del : C₁ ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact subset_sdiff.mpr ⟨hC₁, disjoint_singleton_right.mpr heC₁⟩
    rw [le_linkage_iff hC₁del hdj]
    intro A hC₁A hAC₂
    have hAE : A ⊆ M.E \ {e} := by
      have := hAC₂.trans sdiff_subset
      rwa [delete_ground] at this
    have heA : e ∉ A := fun h ↦ (hAE h).2 rfl
    have hdel_tc := (M ＼ {e}).tutteConn_add_rank A
    have hAs : A \ {e} = A := (disjoint_singleton_right.mpr heA).sdiff_eq_left
    have hcomp : ((M ＼ {e}).E \ A) \ {e} = M.E \ insert e A := by
      rw [delete_ground]
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hrank, delete_rk_eq, hAs, delete_rk_eq, hcomp] at hdel_tc
    have hrkins : M.rk (insert e A) = M.rk A :=
      (mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) heE).mp (M.closure_mono hC₁A he.1)
    have hM_tc := M.tutteConn_add_rank (insert e A)
    have htc_eq : (M ＼ {e}).tutteConn A = M.tutteConn (insert e A) := by omega
    rw [htc_eq]
    refine linkage_le_tutteConn (hC₁A.trans (subset_insert e A)) ?_
    exact insert_subset ⟨heE, heC₂⟩
      (hAC₂.trans (sdiff_subset_sdiff_left (M.delete_subset_ground {e})))

private lemma delete_set_closure_linkage_eq {M : Matroid α} [M.Finite]
    {C₁ C₂ Z : Set α} (hC₁ : C₁ ⊆ M.E) (hC₂ : C₂ ⊆ M.E) (hdj : Disjoint C₁ C₂)
    (hZ : Z ⊆ (M.closure C₁ \ (C₁ ∪ C₂)) ∪ (M.closure C₂ \ (C₁ ∪ C₂))) :
    (M ＼ Z).linkage C₁ C₂ = M.linkage C₁ C₂ := by
  suffices hind : ∀ (n : ℕ) (M : Matroid α) [M.Finite] (Z : Set α),
      C₁ ⊆ M.E → C₂ ⊆ M.E →
      Z ⊆ (M.closure C₁ \ (C₁ ∪ C₂)) ∪ (M.closure C₂ \ (C₁ ∪ C₂)) → Z.ncard = n →
      (M ＼ Z).linkage C₁ C₂ = M.linkage C₁ C₂ from
    hind Z.ncard M Z hC₁ hC₂ hZ rfl
  intro n
  induction n with
  | zero =>
    intro M _ Z hC₁M hC₂M hZM hcard
    have hZE : Z ⊆ M.E := hZM.trans (union_subset
      (sdiff_subset.trans (M.closure_subset_ground C₁))
      (sdiff_subset.trans (M.closure_subset_ground C₂)))
    have hZemp : Z = ∅ := (ncard_eq_zero (M.ground_finite.subset hZE)).mp hcard
    rw [hZemp, delete_empty]
  | succ n ih =>
    intro M _ Z hC₁M hC₂M hZM hcard
    have hZE : Z ⊆ M.E := hZM.trans (union_subset
      (sdiff_subset.trans (M.closure_subset_ground C₁))
      (sdiff_subset.trans (M.closure_subset_ground C₂)))
    have hZfin : Z.Finite := M.ground_finite.subset hZE
    obtain ⟨e, heZ⟩ := (ncard_pos hZfin).mp (by omega)
    have he_cases := hZM heZ
    have henot : e ∉ C₁ ∪ C₂ := he_cases.elim And.right And.right
    have heC₁ : e ∉ C₁ := fun h ↦ henot (Or.inl h)
    have heC₂ : e ∉ C₂ := fun h ↦ henot (Or.inr h)
    have hC₁del : C₁ ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact subset_sdiff.mpr ⟨hC₁M, disjoint_singleton_right.mpr heC₁⟩
    have hC₂del : C₂ ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact subset_sdiff.mpr ⟨hC₂M, disjoint_singleton_right.mpr heC₂⟩
    have hstep1 : (M ＼ {e}).linkage C₁ C₂ = M.linkage C₁ C₂ := by
      rcases he_cases with he1 | he2
      · exact delete_closure_diff_linkage_eq hC₁M hdj he1
      · rw [linkage_comm hC₁del hC₂del,
          delete_closure_diff_linkage_eq hC₂M hdj.symm (union_comm C₁ C₂ ▸ he2),
          linkage_comm hC₂M hC₁M]
    let Z' := Z \ {e}
    have hdelZ : M ＼ Z = (M ＼ {e}) ＼ Z' := by
      rw [delete_delete, singleton_union, insert_sdiff_self_of_mem heZ]
    have hZ'sub : Z' ⊆ ((M ＼ {e}).closure C₁ \ (C₁ ∪ C₂)) ∪
        ((M ＼ {e}).closure C₂ \ (C₁ ∪ C₂)) := by
      rw [M.delete_closure_eq_of_disjoint (disjoint_singleton_right.mpr heC₁),
        M.delete_closure_eq_of_disjoint (disjoint_singleton_right.mpr heC₂)]
      intro z ⟨hzZ, hze⟩
      rcases hZM hzZ with ⟨hz1, hznot⟩ | ⟨hz2, hznot⟩
      · exact Or.inl ⟨⟨hz1, hze⟩, hznot⟩
      · exact Or.inr ⟨⟨hz2, hze⟩, hznot⟩
    have hZ'card : Z'.ncard = n := by
      have h1 := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr heZ) hZfin
      rw [ncard_singleton] at h1
      change Z'.ncard + 1 = Z.ncard at h1
      omega
    rw [hdelZ, ih (M ＼ {e}) Z' hC₁del hC₂del hZ'sub hZ'card, hstep1]

namespace ReducedChordSystem

variable {t : ℕ} (S : ReducedChordSystem α t)

/-- In every `ReducedChordSystem`, the union `S.C₁ ∪ S.C₂` spans `S.N` since each chord element
`S.x i` belongs to the circuit `S.D i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)`. -/
theorem spanning_circuits : S.N.Spanning (S.C₁ ∪ S.C₂) := by
  have hsub : S.C₁ ∪ S.C₂ ⊆ S.N.E := by
    rw [S.ground_eq]
    exact subset_union_left
  rw [spanning_iff_ground_subset_closure hsub]
  intro e he
  rw [S.ground_eq] at he
  rcases he with heC | ⟨i, rfl⟩
  · exact S.N.subset_closure (S.C₁ ∪ S.C₂) hsub heC
  · have hmem := (S.isCircuit_D i).mem_closure_sdiff_singleton_of_mem (S.mem_D i)
    have hDsub : S.D i \ {S.x i} ⊆ S.C₁ ∪ S.C₂ := by
      intro y ⟨hyD, hyx⟩
      exact (S.D_subset i hyD).resolve_left hyx
    exact S.N.closure_mono hDsub hmem

private lemma rk_circuit_union_eq_aux {C : Set α} (hC : S.N.IsCircuit C)
    (honly : ∀ K, S.N.IsCircuit K → K ⊆ C ∪ Set.range S.x → K = C)
    (hdj : Disjoint C S.setX) {X' : Set α} (hX' : X' ⊆ S.setX) :
    S.N.rk (C ∪ X') = S.N.rk C + X'.ncard := by
  obtain ⟨c, hc⟩ := hC.nonempty
  have hcbasis : S.N.IsBasis (C \ {c}) C := hC.sdiff_singleton_isBasis hc
  let B := (C \ {c}) ∪ X'
  have hX'E : X' ⊆ S.N.E := by
    refine hX'.trans ?_
    rw [setX_def, S.ground_eq]
    exact subset_union_right
  have hBE : B ⊆ S.N.E := union_subset hcbasis.indep.subset_ground hX'E
  have hBind : S.N.Indep B := by
    by_contra hnot
    obtain ⟨K, hKB, hK⟩ := ((not_indep_iff hBE).mp hnot).exists_isCircuit_subset
    have hKsub : K ⊆ C ∪ Set.range S.x :=
      hKB.trans (union_subset_union sdiff_subset (hX'.trans_eq S.setX_def))
    have hKeq : K = C := honly K hK hKsub
    rcases hKB (hKeq ▸ hc) with ⟨_, hcc⟩ | hcX'
    · exact hcc rfl
    · exact hdj.le_bot ⟨hc, hX' hcX'⟩
  have hcl : S.N.closure B = S.N.closure (C ∪ X') := by
    apply Subset.antisymm
    · exact S.N.closure_mono (union_subset_union_left X' sdiff_subset)
    · refine S.N.closure_subset_closure_of_subset_closure (union_subset ?_ ?_)
      · exact hcbasis.subset_closure.trans (S.N.closure_mono subset_union_left)
      · exact subset_union_right.trans (S.N.subset_closure B hBE)
  have hrkB : S.N.rk (C ∪ X') = B.ncard := by
    rw [← S.N.rk_closure_eq (C ∪ X'), ← hcl, S.N.rk_closure_eq B, hBind.rk_eq_ncard]
  have hBdj : Disjoint (C \ {c}) X' := hdj.mono sdiff_subset hX'
  rw [hrkB, ncard_union_eq hBdj hcbasis.indep.finite (S.N.ground_finite.subset hX'E),
    ← hcbasis.rk_eq_ncard]

/-- For every subset `X' ⊆ S.setX`, `S.N.rk (S.C₁ ∪ X') = S.N.rk S.C₁ + X'.ncard`. -/
theorem rk_C₁_union_eq {X' : Set α} (hX' : X' ⊆ S.setX) :
    S.N.rk (S.C₁ ∪ X') = S.N.rk S.C₁ + X'.ncard :=
  S.rk_circuit_union_eq_aux S.isCircuit_C₁ S.only_circuit_C₁ S.disjoint_C₁_setX hX'

/-- For every subset `X' ⊆ S.setX`, `S.N.rk (S.C₂ ∪ X') = S.N.rk S.C₂ + X'.ncard`. -/
theorem rk_C₂_union_eq {X' : Set α} (hX' : X' ⊆ S.setX) :
    S.N.rk (S.C₂ ∪ X') = S.N.rk S.C₂ + X'.ncard :=
  S.rk_circuit_union_eq_aux S.isCircuit_C₂ S.only_circuit_C₂ S.disjoint_C₂_setX hX'

/-- Every set `A` separating `S.C₁` from `S.C₂` (`S.C₁ ⊆ A ⊆ S.N.E \ S.C₂`) has Tutte connectivity
`S.N.tutteConn A = t`. -/
theorem tutteConn_eq {A : Set α} (hC₁A : S.C₁ ⊆ A) (hAC₂ : A ⊆ S.N.E \ S.C₂) :
    S.N.tutteConn A = t := by
  let X₁ := A ∩ S.setX
  let X₂ := S.setX \ A
  have hAeq : A = S.C₁ ∪ X₁ := by
    ext e
    simp only [X₁, mem_union, mem_inter_iff]
    refine ⟨fun heA ↦ ?_, fun h ↦ h.elim (fun h1 ↦ hC₁A h1) And.left⟩
    obtain ⟨heE, hnC₂⟩ := hAC₂ heA
    rw [S.ground_eq, ← setX_def] at heE
    rcases heE with (heC₁ | heC₂) | heX
    · exact Or.inl heC₁
    · exact False.elim (hnC₂ heC₂)
    · exact Or.inr ⟨heA, heX⟩
  have hB_eq : S.N.E \ A = S.C₂ ∪ X₂ := by
    ext e
    simp only [X₂, mem_sdiff, mem_union]
    constructor
    · rintro ⟨heE, hnA⟩
      rw [S.ground_eq, ← setX_def] at heE
      rcases heE with (heC₁ | heC₂) | heX
      · exact False.elim (hnA (hC₁A heC₁))
      · exact Or.inl heC₂
      · exact Or.inr ⟨heX, hnA⟩
    · rintro (heC₂ | ⟨heX, hnA⟩)
      · exact ⟨S.isCircuit_C₂.subset_ground heC₂, fun heA ↦ (hAC₂ heA).2 heC₂⟩
      · refine ⟨?_, hnA⟩
        rw [S.ground_eq, ← setX_def]
        exact Or.inr heX
  have hrkA : S.N.rk A = S.N.rk S.C₁ + X₁.ncard := by
    rw [hAeq]
    exact S.rk_C₁_union_eq inter_subset_right
  have hrkB : S.N.rk (S.N.E \ A) = S.N.rk S.C₂ + X₂.ncard := by
    rw [hB_eq]
    exact S.rk_C₂_union_eq sdiff_subset
  have hspan_rk : S.N.rank = S.N.rk S.C₁ + S.N.rk S.C₂ := by
    have heRk := S.spanning_circuits.eRk_eq
    rw [← cast_rk_eq (S.N.isRkFinite_set _), ← S.N.cast_rank_eq, Nat.cast_inj] at heRk
    rw [← heRk, isSkew_iff_rk.mp S.isSkew_circuits]
  have hXfin : S.setX.Finite := by
    refine S.N.ground_finite.subset ?_
    rw [S.ground_eq, ← setX_def]
    exact subset_union_right
  have hXcard : X₁.ncard + X₂.ncard = t := by
    have hdjX : Disjoint X₁ X₂ := disjoint_sdiff_right.mono_left inter_subset_left
    have huX : X₁ ∪ X₂ = S.setX := by
      ext e
      simp only [X₁, X₂, mem_union, mem_inter_iff, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.right And.left,
        fun heX ↦ by_cases (fun heA : e ∈ A ↦ Or.inl ⟨heA, heX⟩) (fun hnA ↦ Or.inr ⟨heX, hnA⟩)⟩
    rw [← ncard_union_eq hdjX (hXfin.subset inter_subset_right) (hXfin.subset sdiff_subset),
      huX, S.ncard_setX]
  have htc := S.N.tutteConn_add_rank A
  omega

/-- The Tutte linkage `S.N.linkage S.C₁ S.C₂` equals `t = |S.setX|`. -/
theorem linkage_eq : S.N.linkage S.C₁ S.C₂ = t := by
  have hC₁sub : S.C₁ ⊆ S.N.E \ S.C₂ :=
    subset_sdiff.mpr ⟨S.isCircuit_C₁.subset_ground, S.disjoint_circuits⟩
  apply le_antisymm
  · exact (linkage_le_tutteConn Subset.rfl hC₁sub).trans_eq (S.tutteConn_eq Subset.rfl hC₁sub)
  · rw [le_linkage_iff S.isCircuit_C₁.subset_ground S.disjoint_circuits]
    intro A hC₁A hAC₂
    exact (S.tutteConn_eq hC₁A hAC₂).ge

/-- Minor lifting of **Scenario S1** from `S.N` to any finite ambient matroid `M` with
`S.N ≤m M`. -/
theorem circumference_bound_of_scenarioS1 {M : Matroid α} [M.Finite] {k : ℕ}
    (hNM : S.N ≤m M) (hS1 : ScenarioS1 S.N S.C₁ S.C₂ k) :
    S.C₁.ncard + S.C₂.ncard + k ≤ 2 * M.circumference := by
  have h1 := ScenarioS1.circumference_bound S.isCircuit_C₁.subset_ground
    S.isCircuit_C₂.subset_ground S.disjoint_circuits hS1
  have h2 := PaperLib.Matroid.IsMinor.circumference_le hNM
  omega

/-- Minor lifting of **Scenario S2** from `S.N` to any finite ambient matroid `M` with
`S.N ≤m M`. -/
theorem circumference_bound_of_scenarioS2 {M : Matroid α} [M.Finite] {k : ℕ}
    (hNM : S.N ≤m M) (hS2 : ScenarioS2 S.N S.C₁ S.C₂ k) :
    S.C₁.ncard + S.C₂.ncard + k ≤ 2 * M.circumference := by
  have h1 := ScenarioS2.circumference_bound S.isCircuit_C₁.subset_ground
    S.isCircuit_C₂.subset_ground S.disjoint_circuits hS2
  have h2 := PaperLib.Matroid.IsMinor.circumference_le hNM
  omega

end ReducedChordSystem

private lemma isMinor_finite {M N : Matroid α} [M.Finite] (hNM : N ≤m M) : N.Finite := by
  obtain ⟨C, D, rfl⟩ := hNM
  infer_instance

private lemma eq_empty_or_eq_of_isCycle_subset_circuit {M N : Matroid α} {C W : Set α}
    (hC : M.IsCircuit C) (hres : N ↾ C = M ↾ C)
    (hW : N.IsCycle W) (hWC : W ⊆ C) : W = ∅ ∨ W = C := by
  obtain ⟨𝒞, _, hcirc, rfl⟩ := Matroid.isCycle_iff.mp hW
  rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨L, hL𝒞⟩
  · exact Or.inl sUnion_empty
  · right
    have hLC : L ⊆ C := (subset_sUnion_of_mem hL𝒞).trans hWC
    have hLres : (N ↾ C).IsCircuit L := (hcirc L hL𝒞).isCircuit_restrict_of_subset hLC
    rw [hres] at hLres
    have hLM : M.IsCircuit L := ((restrict_isCircuit_iff hC.subset_ground).mp hLres).1
    have hLeq : L = C := hLM.eq_of_subset_isCircuit hC hLC
    exact Subset.antisymm hWC (hLeq ▸ subset_sUnion_of_mem hL𝒞)

private lemma delete_restrict_eq_of_disjoint {M : Matroid α} {Z C : Set α}
    (hC : C ⊆ M.E) (hdj : Disjoint C Z) : (M ＼ Z) ↾ C = M ↾ C := by
  rw [delete_eq_restrict]
  exact M.restrict_restrict_eq (subset_sdiff.mpr ⟨hC, hdj⟩)

private lemma delete_localConn_eq_of_disjoint {M : Matroid α} {Z C₁ C₂ : Set α}
    (hdj : Disjoint (C₁ ∪ C₂) Z) : (M ＼ Z).localConn C₁ C₂ = M.localConn C₁ C₂ := by
  rw [localConn_def, M.delete_rk_eq Z C₁, M.delete_rk_eq Z C₂, M.delete_rk_eq Z (C₁ ∪ C₂),
    (hdj.mono_left subset_union_left).sdiff_eq_left,
    (hdj.mono_left subset_union_right).sdiff_eq_left, hdj.sdiff_eq_left, ← localConn_def]

private lemma delete_spanning_of_disjoint {M : Matroid α} {Z U : Set α}
    (hU : U ⊆ M.E) (hdj : Disjoint U Z) (hspan : M.Spanning U) : (M ＼ Z).Spanning U := by
  have hUd : U ⊆ (M ＼ Z).E := M.delete_ground Z ▸ subset_sdiff.mpr ⟨hU, hdj⟩
  rw [spanning_iff_closure_eq hUd, M.delete_closure_eq_of_disjoint hdj,
    (spanning_iff_closure_eq hU).mp hspan, M.delete_ground Z]

private lemma exists_clean_spanning_minor {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hdj : Disjoint C₁ C₂)
    (hskew : M.IsSkew C₁ C₂) :
    ∃ M' : Matroid α, M' ≤m M ∧ C₁ ∪ C₂ ⊆ M'.E ∧ M'.Spanning (C₁ ∪ C₂) ∧
      M'.localConn C₁ C₂ = 0 ∧ M'.linkage C₁ C₂ = M.linkage C₁ C₂ ∧
      M' ↾ C₁ = M ↾ C₁ ∧ M' ↾ C₂ = M ↾ C₂ := by
  obtain ⟨M₁, hM₁M, hCsub₁, hspan₁, hloc₁, hlink₁, hres₁₁, hres₁₂⟩ :=
    lemma_spanning_minor_linkage hC₁.subset_ground hC₂.subset_ground hdj
  have : M₁.Finite := isMinor_finite hM₁M
  let Z₀ := (M₁.closure C₁ \ (C₁ ∪ C₂)) ∪ (M₁.closure C₂ \ (C₁ ∪ C₂))
  have hdjZ₀ : Disjoint (C₁ ∪ C₂) Z₀ :=
    disjoint_left.mpr fun _ hx hz ↦ hz.elim (fun h ↦ h.2 hx) (fun h ↦ h.2 hx)
  have hC₁M₁ : C₁ ⊆ M₁.E := subset_union_left.trans hCsub₁
  have hC₂M₁ : C₂ ⊆ M₁.E := subset_union_right.trans hCsub₁
  refine ⟨M₁ ＼ Z₀, IsMinor.trans ⟨∅, Z₀, by simp⟩ hM₁M, ?_,
    delete_spanning_of_disjoint hCsub₁ hdjZ₀ hspan₁, ?_,
    (delete_set_closure_linkage_eq hC₁M₁ hC₂M₁ hdj Subset.rfl).trans hlink₁,
    (delete_restrict_eq_of_disjoint hC₁M₁ (hdjZ₀.mono_left subset_union_left)).trans hres₁₁,
    (delete_restrict_eq_of_disjoint hC₂M₁ (hdjZ₀.mono_left subset_union_right)).trans hres₁₂⟩
  · rw [delete_ground]
    exact subset_sdiff.mpr ⟨hCsub₁, hdjZ₀⟩
  · rw [delete_localConn_eq_of_disjoint hdjZ₀, hloc₁, isSkew_iff_localConn_eq_zero.mp hskew]

/-- Existence of a reduced binary minor configuration: for any finite binary matroid `M` and
disjoint skew circuits `C₁, C₂` of `M`, there exists `S : ReducedChordSystem α (M.linkage C₁ C₂)`
satisfying `S.N ≤m M`, `S.C₁ = C₁`, and `S.C₂ = C₂`. -/
theorem exists_reducedChordSystem {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hdj : Disjoint C₁ C₂)
    (hskew : M.IsSkew C₁ C₂) :
    ∃ S : ReducedChordSystem α (M.linkage C₁ C₂),
      S.N ≤m M ∧ S.C₁ = C₁ ∧ S.C₂ = C₂ := by
  -- Step 1: Pass to a spanning minor `M' ≤m M` preserving linkage, skewness, and `M ↾ Cᵢ`.
  obtain ⟨M', hM'M, hCsubM', hspanM', hlocM', hlinkM', hresM'₁, hresM'₂⟩ :=
    exists_clean_spanning_minor hC₁ hC₂ hdj hskew
  have : M'.Finite := isMinor_finite hM'M
  have hC₁M' : C₁ ⊆ M'.E := subset_union_left.trans hCsubM'
  have hC₂M' : C₂ ⊆ M'.E := subset_union_right.trans hCsubM'
  -- Step 2: Apply Tutte linking to `M'` and express `N' = (M' ＼ Y) ／ X` with `M'.Indep X`.
  obtain ⟨N', hN'M', hN'E, hN'loc, _, hN'res₁, hN'res₂⟩ := lemma_tutte_linking hC₁M' hC₂M' hdj
  obtain ⟨C₀, D₀, hC₀E, _, hC₀D₀, hN'eq⟩ := hN'M'.exists_eq_contract_delete_disjoint
  obtain ⟨X, hXbasis⟩ := M'.exists_isBasis C₀ hC₀E
  let Y := (C₀ \ X) ∪ D₀
  have hXYdj : Disjoint X Y :=
    Disjoint.union_right disjoint_sdiff_right (hC₀D₀.mono_left hXbasis.subset)
  let N := M' ＼ Y
  have hNM : N ≤m M := IsMinor.trans ⟨∅, Y, by simp [N]⟩ hM'M
  have hNfin : N.Finite := isMinor_finite hNM
  have hNbin : N.IsBinary := hbin.minor hNM
  have hN_contract : N ／ X = N' := by
    rw [hN'eq, hXbasis.contract_eq_contract_delete, delete_delete, M'.contract_delete_comm hXYdj]
  -- Step 3: Establish ground set, circuits, skewness, uniqueness in `Cᵢ ∪ X`, and `|X|`.
  have hXN : X ⊆ N.E :=
    (delete_ground M' Y).symm ▸ subset_sdiff.mpr ⟨hXbasis.subset.trans hC₀E, hXYdj⟩
  have hNE_sdiff : N.E \ X = C₁ ∪ C₂ := by rw [← contract_ground N X, hN_contract, hN'E]
  have hdj_CX : Disjoint (C₁ ∪ C₂) X := hNE_sdiff ▸ disjoint_sdiff_left
  have hNE : N.E = C₁ ∪ C₂ ∪ X := by rw [← hNE_sdiff, sdiff_union_of_subset hXN]
  have hCsubN : C₁ ∪ C₂ ⊆ N.E := hNE ▸ subset_union_left
  have hdj_CY : Disjoint (C₁ ∪ C₂) Y := (subset_sdiff.mp (delete_ground M' Y ▸ hCsubN)).2
  have hresN₁ : N ↾ C₁ = M ↾ C₁ :=
    (delete_restrict_eq_of_disjoint hC₁M' (hdj_CY.mono_left subset_union_left)).trans hresM'₁
  have hresN₂ : N ↾ C₂ = M ↾ C₂ :=
    (delete_restrict_eq_of_disjoint hC₂M' (hdj_CY.mono_left subset_union_right)).trans hresM'₂
  have hNC₁ : N.IsCircuit C₁ :=
    ((restrict_isCircuit_iff (subset_union_left.trans hCsubN)).mp
      (hresN₁.symm ▸ hC₁.isCircuit_restrict_of_subset Subset.rfl)).1
  have hNC₂ : N.IsCircuit C₂ :=
    ((restrict_isCircuit_iff (subset_union_right.trans hCsubN)).mp
      (hresN₂.symm ▸ hC₂.isCircuit_restrict_of_subset Subset.rfl)).1
  have hNskew : N.IsSkew C₁ C₂ :=
    isSkew_iff_localConn_eq_zero.mpr ((delete_localConn_eq_of_disjoint hdj_CY).trans hlocM')
  have hNXind : N.Indep X := delete_indep_iff.mpr ⟨hXbasis.indep, hXYdj⟩
  have hNspan : N.Spanning (C₁ ∪ C₂) := delete_spanning_of_disjoint hCsubM' hdj_CY hspanM'
  have honly₁ : ∀ K, N.IsCircuit K → K ⊆ C₁ ∪ X → K = C₁ := fun K hK hKsub ↦ by
    have hKcyc : N'.IsCycle (K \ X) := hN_contract ▸ hK.isCycle.contract_sdiff hNbin X
    have hKXsub : K \ X ⊆ C₁ := fun e ⟨heK, heX⟩ ↦ (hKsub heK).resolve_right heX
    rcases eq_empty_or_eq_of_isCycle_subset_circuit hC₁ (hN'res₁.trans hresM'₁) hKcyc hKXsub with
      hemp | heq
    · exact False.elim (hK.not_indep (hNXind.subset (sdiff_eq_empty.mp hemp)))
    · exact (hNC₁.eq_of_subset_isCircuit hK (heq ▸ sdiff_subset)).symm
  have honly₂ : ∀ K, N.IsCircuit K → K ⊆ C₂ ∪ X → K = C₂ := fun K hK hKsub ↦ by
    have hKcyc : N'.IsCycle (K \ X) := hN_contract ▸ hK.isCycle.contract_sdiff hNbin X
    have hKXsub : K \ X ⊆ C₂ := fun e ⟨heK, heX⟩ ↦ (hKsub heK).resolve_right heX
    rcases eq_empty_or_eq_of_isCycle_subset_circuit hC₂ (hN'res₂.trans hresM'₂) hKcyc hKXsub with
      hemp | heq
    · exact False.elim (hK.not_indep (hNXind.subset (sdiff_eq_empty.mp hemp)))
    · exact (hNC₂.eq_of_subset_isCircuit hK (heq ▸ sdiff_subset)).symm
  have hXncard : X.ncard = M.linkage C₁ C₂ := by
    have : N'.Finite := hN_contract ▸ inferInstance
    have h1 := localConn_add_rk_union (M := N') C₁ C₂
    have hrk₁ : N'.rk C₁ = N.rk C₁ := by
      rw [← N'.restrict_rk_eq Subset.rfl, hN'res₁, hresM'₁, ← hresN₁, N.restrict_rk_eq Subset.rfl]
    have hrk₂ : N'.rk C₂ = N.rk C₂ := by
      rw [← N'.restrict_rk_eq Subset.rfl, hN'res₂, hresM'₂, ← hresN₂, N.restrict_rk_eq Subset.rfl]
    have hskew_rk : N.rk (C₁ ∪ C₂) = N.rk C₁ + N.rk C₂ := isSkew_iff_rk.mp hNskew
    have hspan_rk : N.rk ((C₁ ∪ C₂) ∪ X) = N.rk (C₁ ∪ C₂) := by
      rw [← hNE, N.rk_ground]
      have heRk := hNspan.eRk_eq
      rw [← cast_rk_eq (N.isRkFinite_set _), ← N.cast_rank_eq, Nat.cast_inj] at heRk
      exact heRk.symm
    have hcon_rk : N'.rk (C₁ ∪ C₂) + X.ncard = N.rk ((C₁ ∪ C₂) ∪ X) := by
      rw [← hNXind.rk_eq_ncard, ← hN_contract]
      exact N.contract_rk_add_rk_eq X (C₁ ∪ C₂)
    have hloc_eq : N'.localConn C₁ C₂ = M.linkage C₁ C₂ := hN'loc.trans hlinkM'
    omega
  -- Step 4: Enumerate `X` by `x : Fin (M.linkage C₁ C₂) ↪ α` and select fundamental chords `D i`.
  have : Finite X := (N.ground_finite.subset hXN).to_subtype
  let eX : Fin (M.linkage C₁ C₂) ≃ X :=
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq X).trans hXncard)).symm
  let xEmb : Fin (M.linkage C₁ C₂) ↪ α := eX.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange_x : Set.range xEmb = X := by
    ext a
    simp only [xEmb, mem_range, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eX i).2, fun ha ↦ ⟨eX.symm ⟨a, ha⟩, by simp⟩⟩
  have hexD : ∀ i : Fin (M.linkage C₁ C₂),
      ∃ D, N.IsCircuit D ∧ xEmb i ∈ D ∧ D ⊆ insert (xEmb i) (C₁ ∪ C₂) := fun i ↦ by
    have hxX : xEmb i ∈ X := hrange_x ▸ mem_range_self i
    refine Matroid.exists_isCircuit_mem_union_singleton hCsubN ?_
    rw [(spanning_iff_closure_eq hCsubN).mp hNspan]
    exact ⟨hXN hxX, fun hC ↦ hdj_CX.le_bot ⟨hC, hxX⟩⟩
  choose D hD using hexD
  exact ⟨{
    N := N, isFinite := hNfin, isBinary := hNbin, C₁ := C₁, C₂ := C₂
    isCircuit_C₁ := hNC₁, isCircuit_C₂ := hNC₂, disjoint_circuits := hdj, isSkew_circuits := hNskew
    x := xEmb, ground_eq := hrange_x.symm ▸ hNE, disjoint_X := hrange_x.symm ▸ hdj_CX
    only_circuit_C₁ := hrange_x.symm ▸ honly₁, only_circuit_C₂ := hrange_x.symm ▸ honly₂
    D := D, isCircuit_D := fun i ↦ (hD i).1, mem_D := fun i ↦ (hD i).2.1
    D_subset := fun i ↦ (hD i).2.2 }, hNM, rfl, rfl⟩

end MinorReduction

/-! ### 4. Symmetry, Deletion Subsystems, and Chord Replacement on `ReducedChordSystem` -/

section SubsystemOperations

namespace ReducedChordSystem

variable {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)

/-- Swap the roles of `C₁` and `C₂` in a `ReducedChordSystem`, exchanging `partD₁` and `partD₂`
while preserving `N`, `x`, `D`, and `cycleD`. -/
def swapCircuits : ReducedChordSystem α t where
  N := S.N
  isFinite := S.isFinite
  isBinary := S.isBinary
  C₁ := S.C₂
  C₂ := S.C₁
  isCircuit_C₁ := S.isCircuit_C₂
  isCircuit_C₂ := S.isCircuit_C₁
  disjoint_circuits := S.disjoint_circuits.symm
  isSkew_circuits := S.isSkew_circuits.symm
  x := S.x
  ground_eq := union_comm S.C₁ S.C₂ ▸ S.ground_eq
  disjoint_X := union_comm S.C₁ S.C₂ ▸ S.disjoint_X
  only_circuit_C₁ := S.only_circuit_C₂
  only_circuit_C₂ := S.only_circuit_C₁
  D := S.D
  isCircuit_D := S.isCircuit_D
  mem_D := S.mem_D
  D_subset := fun i ↦ union_comm S.C₁ S.C₂ ▸ S.D_subset i

@[simp] lemma swapCircuits_N : S.swapCircuits.N = S.N := by rfl
@[simp] lemma swapCircuits_C₁ : S.swapCircuits.C₁ = S.C₂ := by rfl
@[simp] lemma swapCircuits_C₂ : S.swapCircuits.C₂ = S.C₁ := by rfl
@[simp] lemma swapCircuits_x : S.swapCircuits.x = S.x := by rfl
@[simp] lemma swapCircuits_D : S.swapCircuits.D = S.D := by rfl
@[simp] lemma swapCircuits_swapCircuits : S.swapCircuits.swapCircuits = S := by rfl

@[simp] lemma swapCircuits_setX : S.swapCircuits.setX = S.setX := by
  rw [setX_def, setX_def, swapCircuits_x]

@[simp] lemma swapCircuits_cycleD (I : Finset (Fin t)) :
    S.swapCircuits.cycleD I = S.cycleD I := by
  rw [cycleD_def, cycleD_def, swapCircuits_D]

@[simp] lemma swapCircuits_partD₁ (I : Finset (Fin t)) :
    S.swapCircuits.partD₁ I = S.partD₂ I := by
  rw [partD₁_def, partD₂_def, swapCircuits_cycleD, swapCircuits_C₁]

@[simp] lemma swapCircuits_partD₂ (I : Finset (Fin t)) :
    S.swapCircuits.partD₂ I = S.partD₁ I := by
  rw [partD₂_def, partD₁_def, swapCircuits_cycleD, swapCircuits_C₂]

private lemma finsetSymmDiff_map {ι κ : Type*} (J : Finset ι) (f : ι ↪ κ) (g : κ → Set α) :
    Set.finsetSymmDiff (J.map f) g = Set.finsetSymmDiff J (g ∘ f) := by
  classical
  ext e
  rw [Set.mem_finsetSymmDiff_iff_of_decidable, Set.mem_finsetSymmDiff_iff_of_decidable,
    Finset.filter_map, Finset.card_map]
  exact iff_of_eq (congr_arg (Odd ∘ Finset.card) (Finset.filter_congr fun _ _ ↦ Iff.rfl))

/-- Restrict a `ReducedChordSystem α t` along an index embedding `f : Fin p ↪ Fin t` by deleting
all chord elements outside `range (f.trans S.x)` from `S.N` and reindexing `x` and `D` along `f`. -/
def subminor {p : ℕ} (f : Fin p ↪ Fin t) : ReducedChordSystem α p :=
  let Z : Set α := S.setX \ Set.range (f.trans S.x)
  have hZsub : Z ⊆ S.setX := sdiff_subset
  have hdjX : Disjoint (S.C₁ ∪ S.C₂) S.setX := S.setX_def ▸ S.disjoint_X
  have hdjCZ : Disjoint (S.C₁ ∪ S.C₂) Z := hdjX.mono_right hZsub
  have hminor : S.N ＼ Z ≤m S.N := ⟨∅, Z, by simp⟩
  have hrange : Set.range (f.trans S.x) ⊆ S.setX := by
    rw [S.setX_def]
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  { N := S.N ＼ Z
    isFinite := inferInstance
    isBinary := S.isBinary.minor hminor
    C₁ := S.C₁
    C₂ := S.C₂
    isCircuit_C₁ := delete_isCircuit_iff.mpr ⟨S.isCircuit_C₁, hdjCZ.mono_left subset_union_left⟩
    isCircuit_C₂ := delete_isCircuit_iff.mpr ⟨S.isCircuit_C₂, hdjCZ.mono_left subset_union_right⟩
    disjoint_circuits := S.disjoint_circuits
    isSkew_circuits := by
      rw [isSkew_iff_eRk, delete_eRk_eq, delete_eRk_eq, delete_eRk_eq,
        hdjCZ.sdiff_eq_left, (hdjCZ.mono_left subset_union_left).sdiff_eq_left,
        (hdjCZ.mono_left subset_union_right).sdiff_eq_left]
      exact isSkew_iff_eRk.mp S.isSkew_circuits
    x := f.trans S.x
    ground_eq := by
      rw [delete_ground, S.ground_eq, ← S.setX_def]
      ext e
      simp only [Z, mem_sdiff, mem_union]
      constructor
      · rintro ⟨heC | heX, hnot⟩
        · exact Or.inl heC
        · exact Or.inr (by_contra fun hnr ↦ hnot ⟨heX, hnr⟩)
      · rintro (heC | her)
        · exact ⟨Or.inl heC, fun ⟨heX, _⟩ ↦ hdjX.le_bot ⟨heC, heX⟩⟩
        · exact ⟨Or.inr (hrange her), fun ⟨_, hnr⟩ ↦ hnr her⟩
    disjoint_X := S.disjoint_X.mono_right (hrange.trans_eq S.setX_def)
    only_circuit_C₁ := fun K hK hKsub ↦
      S.only_circuit_C₁ K (delete_isCircuit_iff.mp hK).1
        (hKsub.trans (union_subset_union_right S.C₁ (hrange.trans_eq S.setX_def)))
    only_circuit_C₂ := fun K hK hKsub ↦
      S.only_circuit_C₂ K (delete_isCircuit_iff.mp hK).1
        (hKsub.trans (union_subset_union_right S.C₂ (hrange.trans_eq S.setX_def)))
    D := S.D ∘ f
    isCircuit_D := fun i ↦ by
      refine delete_isCircuit_iff.mpr ⟨S.isCircuit_D (f i), disjoint_left.mpr fun e heD heZ ↦ ?_⟩
      rcases S.D_subset (f i) heD with rfl | heC
      · exact heZ.2 ⟨i, rfl⟩
      · exact hdjCZ.le_bot ⟨heC, heZ⟩
    mem_D := fun i ↦ S.mem_D (f i)
    D_subset := fun i ↦ S.D_subset (f i) }

/-- The underlying matroid `(S.subminor f).N` is a deletion minor of `S.N`. -/
lemma subminor_N_eq {p : ℕ} (f : Fin p ↪ Fin t) :
    (S.subminor f).N = S.N ＼ (S.setX \ Set.range (f.trans S.x)) := by rfl

/-- `(S.subminor f).N` is a minor of `S.N`. -/
theorem subminor_isMinor {p : ℕ} (f : Fin p ↪ Fin t) : (S.subminor f).N ≤m S.N :=
  ⟨∅, S.setX \ Set.range (f.trans S.x), by simp [subminor_N_eq]⟩

@[simp] lemma subminor_C₁ {p : ℕ} (f : Fin p ↪ Fin t) : (S.subminor f).C₁ = S.C₁ := by rfl
@[simp] lemma subminor_C₂ {p : ℕ} (f : Fin p ↪ Fin t) : (S.subminor f).C₂ = S.C₂ := by rfl
@[simp] lemma subminor_x {p : ℕ} (f : Fin p ↪ Fin t) : (S.subminor f).x = f.trans S.x := by rfl
@[simp] lemma subminor_D {p : ℕ} (f : Fin p ↪ Fin t) (i : Fin p) :
    (S.subminor f).D i = S.D (f i) := by rfl

@[simp] lemma subminor_cycleD {p : ℕ} (f : Fin p ↪ Fin t) (J : Finset (Fin p)) :
    (S.subminor f).cycleD J = S.cycleD (J.map f) := by
  rw [cycleD_def, cycleD_def, finsetSymmDiff_map]
  rfl

@[simp] lemma subminor_partD₁ {p : ℕ} (f : Fin p ↪ Fin t) (J : Finset (Fin p)) :
    (S.subminor f).partD₁ J = S.partD₁ (J.map f) := by
  rw [partD₁_def, partD₁_def, subminor_cycleD, subminor_C₁]

@[simp] lemma subminor_partD₂ {p : ℕ} (f : Fin p ↪ Fin t) (J : Finset (Fin p)) :
    (S.subminor f).partD₂ J = S.partD₂ (J.map f) := by
  rw [partD₂_def, partD₂_def, subminor_cycleD, subminor_C₂]

private lemma disjoint_deleted_of_subset_subminor {p : ℕ} (f : Fin p ↪ Fin t) {W : Set α}
    (hW : W ⊆ (S.subminor f).N.E) :
    Disjoint W (S.setX \ Set.range (f.trans S.x)) := by
  rw [subminor_N_eq, delete_ground] at hW
  exact (subset_sdiff.mp hW).2

private lemma cycleD_map_subset_subminor_ground {p : ℕ} (f : Fin p ↪ Fin t) (J : Finset (Fin p)) :
    S.cycleD (J.map f) ⊆ (S.subminor f).N.E := by
  rw [← S.subminor_cycleD f J]
  exact ((S.subminor f).cycleD_isCycle J).subset_ground

/-- A subset `W ⊆ (S.subminor f).N.E` is a circuit of `(S.subminor f).N` if and only if it is a
circuit of `S.N`. -/
theorem subminor_isCircuit_iff_of_subset {p : ℕ} (f : Fin p ↪ Fin t) {W : Set α}
    (hW : W ⊆ (S.subminor f).N.E) :
    (S.subminor f).N.IsCircuit W ↔ S.N.IsCircuit W := by
  rw [subminor_N_eq, delete_isCircuit_iff,
    and_iff_left (S.disjoint_deleted_of_subset_subminor f hW)]

/-- Exact equivalence for `(S.subminor f).cycleD J ∆ C₁` being a circuit in `(S.subminor f).N`
versus `S.N`. -/
theorem subminor_isCircuit_symmDiff_C₁_iff {p : ℕ} (f : Fin p ↪ Fin t) (J : Finset (Fin p)) :
    (S.subminor f).N.IsCircuit (symmDiff ((S.subminor f).cycleD J) (S.subminor f).C₁) ↔
      S.N.IsCircuit (symmDiff (S.cycleD (J.map f)) S.C₁) := by
  have hsub : symmDiff ((S.subminor f).cycleD J) (S.subminor f).C₁ ⊆ (S.subminor f).N.E :=
    symmDiff_subset_union.trans (union_subset
      ((S.subminor f).cycleD_isCycle J).subset_ground (S.subminor f).isCircuit_C₁.subset_ground)
  rw [S.subminor_isCircuit_iff_of_subset f hsub, subminor_cycleD, subminor_C₁]

/-- Exact equivalence for `(S.subminor f).cycleD J ∆ C₂` being a circuit in `(S.subminor f).N`
versus `S.N`. -/
theorem subminor_isCircuit_symmDiff_C₂_iff {p : ℕ} (f : Fin p ↪ Fin t) (J : Finset (Fin p)) :
    (S.subminor f).N.IsCircuit (symmDiff ((S.subminor f).cycleD J) (S.subminor f).C₂) ↔
      S.N.IsCircuit (symmDiff (S.cycleD (J.map f)) S.C₂) := by
  have hsub : symmDiff ((S.subminor f).cycleD J) (S.subminor f).C₂ ⊆ (S.subminor f).N.E :=
    symmDiff_subset_union.trans (union_subset
      ((S.subminor f).cycleD_isCycle J).subset_ground (S.subminor f).isCircuit_C₂.subset_ground)
  rw [S.subminor_isCircuit_iff_of_subset f hsub, subminor_cycleD, subminor_C₂]

/-- Exact equivalence for `IsITriple` between `S.subminor f` and `S` along `Finset.map f`. -/
theorem subminor_isITriple_iff {p : ℕ} (f : Fin p ↪ Fin t)
    {J J₁ J₂ : Finset (Fin p)} {H : Set α} :
    (S.subminor f).IsITriple J J₁ J₂ H ↔
      S.IsITriple (J.map f) (J₁.map f) (J₂.map f) H := by
  rw [isITriple_iff, isITriple_iff]
  have hdj_iff : Disjoint (J₁.map f) (J₂.map f) ↔ Disjoint J₁ J₂ := Finset.disjoint_map f
  have hu_iff : J₁.map f ∪ J₂.map f = J.map f ↔ J₁ ∪ J₂ = J := by
    rw [← Finset.map_union, Finset.map_inj]
  have hne₁ : (J₁.map f).Nonempty ↔ J₁.Nonempty := Finset.map_nonempty
  have hne₂ : (J₂.map f).Nonempty ↔ J₂.Nonempty := Finset.map_nonempty
  rw [hdj_iff, hu_iff, hne₁, hne₂, subminor_C₁, subminor_C₂, subminor_cycleD]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hZsub : S.setX \ Set.range (f.trans S.x) ⊆ S.setX := sdiff_subset
  have hr_eq : Set.range (f.trans S.x) = (S.subminor f).setX := by
    rw [setX_def, subminor_x]
  have hsetX_sub : (S.subminor f).setX ⊆ S.setX := by
    rw [← hr_eq, S.setX_def]
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  constructor
  · rintro ⟨hHcyc, hHsub, G₁, G₂, hG₁, hG₂, hGdj, hGu, hGX₁, hGX₂, hGH⟩
    refine ⟨isCycle_of_delete hHcyc, hHsub, G₁, G₂, isCycle_of_delete hG₁,
      isCycle_of_delete hG₂, hGdj, hGu, ?_, ?_, ?_⟩
    · have hG₁E := hG₁.subset_ground
      rw [S.subminor_N_eq f, delete_ground, hr_eq] at hG₁E
      have hG₁X : G₁ ∩ S.setX = G₁ ∩ (S.subminor f).setX := by
        ext e
        simp only [mem_inter_iff]
        refine ⟨fun ⟨heG₁, heX⟩ ↦ ⟨heG₁, ?_⟩, fun ⟨heG₁, heX'⟩ ↦ ⟨heG₁, hsetX_sub heX'⟩⟩
        exact by_contra fun hnr ↦ (hG₁E heG₁).2 ⟨heX, hnr⟩
      have hDX : (S.subminor f).cycleD J₁ ∩ (S.subminor f).setX =
          S.cycleD (J₁.map f) ∩ S.setX := by
        rw [(S.subminor f).cycleD_inter_setX, S.cycleD_inter_setX, subminor_x, Finset.coe_map,
          ← image_comp]
        rfl
      rw [hG₁X, hGX₁, hDX]
    · have hG₂E := hG₂.subset_ground
      rw [S.subminor_N_eq f, delete_ground, hr_eq] at hG₂E
      have hG₂X : G₂ ∩ S.setX = G₂ ∩ (S.subminor f).setX := by
        ext e
        simp only [mem_inter_iff]
        refine ⟨fun ⟨heG₂, heX⟩ ↦ ⟨heG₂, ?_⟩, fun ⟨heG₂, heX'⟩ ↦ ⟨heG₂, hsetX_sub heX'⟩⟩
        exact by_contra fun hnr ↦ (hG₂E heG₂).2 ⟨heX, hnr⟩
      have hDX : (S.subminor f).cycleD J₂ ∩ (S.subminor f).setX =
          S.cycleD (J₂.map f) ∩ S.setX := by
        rw [(S.subminor f).cycleD_inter_setX, S.cycleD_inter_setX, subminor_x, Finset.coe_map,
          ← image_comp]
        rfl
      rw [hG₂X, hGX₂, hDX]
    · rwa [S.subminor_cycleD f J₁] at hGH
  · rintro ⟨hHcyc, hHsub, G₁, G₂, hG₁, hG₂, hGdj, hGu, hGX₁, hGX₂, hGH⟩
    let Z := S.setX \ Set.range (f.trans S.x)
    have hHZ : Disjoint H Z :=
      (S.disjoint_X.mono_left hHsub).mono_right (hZsub.trans_eq S.setX_def)
    have hWZ : Disjoint (symmDiff (S.cycleD (J.map f)) S.C₁) Z :=
      S.disjoint_deleted_of_subset_subminor f <| symmDiff_subset_union.trans <|
        union_subset (S.cycleD_map_subset_subminor_ground f J)
          (S.subminor f).isCircuit_C₁.subset_ground
    have hG₁Z : Disjoint G₁ Z := hWZ.mono_left (subset_union_left.trans hGu.subset)
    have hG₂Z : Disjoint G₂ Z := hWZ.mono_left (subset_union_right.trans hGu.subset)
    refine ⟨hHcyc.delete S.isBinary hHZ, hHsub, G₁, G₂, hG₁.delete S.isBinary hG₁Z,
      hG₂.delete S.isBinary hG₂Z, hGdj, hGu, ?_, ?_, ?_⟩
    · have h1 := congr_arg (· ∩ (S.subminor f).setX) hGX₁
      have hinter : S.setX ∩ (S.subminor f).setX = (S.subminor f).setX :=
        inter_eq_right.mpr hsetX_sub
      simpa only [inter_assoc, hinter, S.subminor_cycleD f J₁] using h1
    · have h2 := congr_arg (· ∩ (S.subminor f).setX) hGX₂
      have hinter : S.setX ∩ (S.subminor f).setX = (S.subminor f).setX :=
        inter_eq_right.mpr hsetX_sub
      simpa only [inter_assoc, hinter, S.subminor_cycleD f J₂] using h2
    · rwa [S.subminor_cycleD f J₁]

/-- Lifting **Scenario S1** from `S.subminor f` back to `S`. -/
theorem subminor_scenarioS1 {p k : ℕ} (f : Fin p ↪ Fin t)
    (h : ScenarioS1 (S.subminor f).N (S.subminor f).C₁ (S.subminor f).C₂ k) :
    ScenarioS1 S.N S.C₁ S.C₂ k :=
  scenarioS1_of_delete h

/-- Lifting **Scenario S2** from `S.subminor f` back to `S`. -/
theorem subminor_scenarioS2 {p k : ℕ} (f : Fin p ↪ Fin t)
    (h : ScenarioS2 (S.subminor f).N (S.subminor f).C₁ (S.subminor f).C₂ k) :
    ScenarioS2 S.N S.C₁ S.C₂ k :=
  scenarioS2_of_delete h

/-- Replace all fundamental chord circuits `S.D` simultaneously by any family `D'` of circuits of
`S.N` satisfying `S.x i ∈ D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)`. -/
def replaceAllChords (D' : Fin t → Set α)
    (hD' : ∀ i, S.N.IsCircuit (D' i))
    (hmem : ∀ i, S.x i ∈ D' i)
    (hsub : ∀ i, D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)) : ReducedChordSystem α t where
  N := S.N
  isFinite := S.isFinite
  isBinary := S.isBinary
  C₁ := S.C₁
  C₂ := S.C₂
  isCircuit_C₁ := S.isCircuit_C₁
  isCircuit_C₂ := S.isCircuit_C₂
  disjoint_circuits := S.disjoint_circuits
  isSkew_circuits := S.isSkew_circuits
  x := S.x
  ground_eq := S.ground_eq
  disjoint_X := S.disjoint_X
  only_circuit_C₁ := S.only_circuit_C₁
  only_circuit_C₂ := S.only_circuit_C₂
  D := D'
  isCircuit_D := hD'
  mem_D := hmem
  D_subset := hsub

@[simp] lemma replaceAllChords_N (D' : Fin t → Set α)
    (hD' : ∀ i, S.N.IsCircuit (D' i)) (hmem : ∀ i, S.x i ∈ D' i)
    (hsub : ∀ i, D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)) :
    (S.replaceAllChords D' hD' hmem hsub).N = S.N := by rfl

@[simp] lemma replaceAllChords_C₁ (D' : Fin t → Set α)
    (hD' : ∀ i, S.N.IsCircuit (D' i)) (hmem : ∀ i, S.x i ∈ D' i)
    (hsub : ∀ i, D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)) :
    (S.replaceAllChords D' hD' hmem hsub).C₁ = S.C₁ := by rfl

@[simp] lemma replaceAllChords_C₂ (D' : Fin t → Set α)
    (hD' : ∀ i, S.N.IsCircuit (D' i)) (hmem : ∀ i, S.x i ∈ D' i)
    (hsub : ∀ i, D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)) :
    (S.replaceAllChords D' hD' hmem hsub).C₂ = S.C₂ := by rfl

@[simp] lemma replaceAllChords_x (D' : Fin t → Set α)
    (hD' : ∀ i, S.N.IsCircuit (D' i)) (hmem : ∀ i, S.x i ∈ D' i)
    (hsub : ∀ i, D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)) :
    (S.replaceAllChords D' hD' hmem hsub).x = S.x := by rfl

@[simp] lemma replaceAllChords_D (D' : Fin t → Set α)
    (hD' : ∀ i, S.N.IsCircuit (D' i)) (hmem : ∀ i, S.x i ∈ D' i)
    (hsub : ∀ i, D' i ⊆ insert (S.x i) (S.C₁ ∪ S.C₂)) (i : Fin t) :
    (S.replaceAllChords D' hD' hmem hsub).D i = D' i := by rfl

/-- When every chord `S.D i` is replaced by `symmDiff (S.D i) C` for a fixed set `C`, the chord sum
`cycleD I` equals `S.cycleD I` when `I.card` is even and `symmDiff (S.cycleD I) C` when `I.card` is
odd. -/
theorem replaceAllChords_cycleD_symmDiff (C : Set α)
    (hD' : ∀ i, S.N.IsCircuit (symmDiff (S.D i) C))
    (hmem : ∀ i, S.x i ∈ symmDiff (S.D i) C)
    (hsub : ∀ i, symmDiff (S.D i) C ⊆ insert (S.x i) (S.C₁ ∪ S.C₂))
    (I : Finset (Fin t)) :
    (S.replaceAllChords (fun i ↦ symmDiff (S.D i) C) hD' hmem hsub).cycleD I =
      if Even I.card then S.cycleD I else symmDiff (S.cycleD I) C := by
  classical
  let S' := S.replaceAllChords (fun i ↦ symmDiff (S.D i) C) hD' hmem hsub
  change S'.cycleD I = if Even I.card then S.cycleD I else symmDiff (S.cycleD I) C
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdj : Disjoint ({a} : Finset (Fin t)) s := Finset.disjoint_singleton_left.mpr ha
    have hS' : S'.cycleD (insert a s) = symmDiff (symmDiff (S.D a) C) (S'.cycleD s) := by
      rw [← Finset.singleton_union, S'.cycleD_union_disjoint hdj, S'.cycleD_singleton]
      rfl
    have hS : S.cycleD (insert a s) = symmDiff (S.D a) (S.cycleD s) := by
      rw [← Finset.singleton_union, S.cycleD_union_disjoint hdj, S.cycleD_singleton]
    rw [hS', ih, hS]
    simp only [Finset.card_insert_of_notMem ha, Nat.even_add_one]
    by_cases hev : Even s.card
    · simp only [hev, not_true_eq_false, ↓reduceIte]
      ext e
      by_cases h1 : e ∈ S.D a <;> by_cases h2 : e ∈ S.cycleD s <;> by_cases h3 : e ∈ C <;>
        simp [mem_symmDiff, h1, h2, h3]
    · simp only [hev, not_false_eq_true, ↓reduceIte]
      ext e
      by_cases h1 : e ∈ S.D a <;> by_cases h2 : e ∈ S.cycleD s <;> by_cases h3 : e ∈ C <;>
        simp [mem_symmDiff, h1, h2, h3]

/-- Replace a single chord circuit `S.D i₀` by `D'` while keeping `N`, `C₁`, `C₂`, `x`, and all
other chord circuits unchanged. -/
def replaceChord (i₀ : Fin t) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) : ReducedChordSystem α t :=
  S.replaceAllChords (fun i ↦ if i = i₀ then D' else S.D i)
    (fun i ↦ by split_ifs with h <;> [exact hD'; exact S.isCircuit_D i])
    (fun i ↦ by split_ifs with h <;> [exact h ▸ hmem; exact S.mem_D i])
    (fun i ↦ by split_ifs with h <;> [exact h ▸ hsub; exact S.D_subset i])

@[simp] lemma replaceChord_N (i₀ : Fin t) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) :
    (S.replaceChord i₀ D' hD' hmem hsub).N = S.N := by rfl

@[simp] lemma replaceChord_C₁ (i₀ : Fin t) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) :
    (S.replaceChord i₀ D' hD' hmem hsub).C₁ = S.C₁ := by rfl

@[simp] lemma replaceChord_C₂ (i₀ : Fin t) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) :
    (S.replaceChord i₀ D' hD' hmem hsub).C₂ = S.C₂ := by rfl

@[simp] lemma replaceChord_x (i₀ : Fin t) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) :
    (S.replaceChord i₀ D' hD' hmem hsub).x = S.x := by rfl

@[simp] lemma replaceChord_D_self (i₀ : Fin t) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) :
    (S.replaceChord i₀ D' hD' hmem hsub).D i₀ = D' := by
  simp [replaceChord]

/-- Replacing chord `i₀` leaves `S.D i` unchanged for `i ≠ i₀`. -/
lemma replaceChord_D_of_ne {i i₀ : Fin t} (hne : i ≠ i₀) (D' : Set α)
    (hD' : S.N.IsCircuit D') (hmem : S.x i₀ ∈ D')
    (hsub : D' ⊆ insert (S.x i₀) (S.C₁ ∪ S.C₂)) :
    (S.replaceChord i₀ D' hD' hmem hsub).D i = S.D i := by
  simp [replaceChord, hne]

end ReducedChordSystem

end SubsystemOperations

/-! ### 5. Non-Empty Chord Parts and Non-Circuit Cycle Splitting -/

section NonCircuitSplitting

variable {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)

/-- For every nonempty index set `I ⊆ Fin t`, both `S.partD₁ I` and `S.partD₂ I` are nonempty
proper subsets of `S.C₁` and `S.C₂`, and no nonempty cycle of `S.N` inside `S.C₁ ∪ S.C₂` is
contained in `S.cycleD I ∆ S.C₁` or `S.cycleD I ∆ S.C₂`. -/
theorem obs_noempty {I : Finset (Fin t)} (hI : I.Nonempty) :
    (S.partD₁ I).Nonempty ∧ S.partD₁ I ⊂ S.C₁ ∧
      (S.partD₂ I).Nonempty ∧ S.partD₂ I ⊂ S.C₂ ∧
      (∀ H, S.N.IsCycle H → H ⊆ S.C₁ ∪ S.C₂ → H.Nonempty → ¬ H ⊆ symmDiff (S.cycleD I) S.C₁) ∧
      (∀ H, S.N.IsCycle H → H ⊆ S.C₁ ∪ S.C₂ → H.Nonempty → ¬ H ⊆ symmDiff (S.cycleD I) S.C₂) :=
  ⟨S.partD₁_nonempty hI, S.partD₁_ssubset hI, S.partD₂_nonempty hI, S.partD₂_ssubset hI,
    fun _ hHcyc hHsub hHne ↦ S.no_nonempty_cycle_subset_symmDiff_C₁ hI hHcyc hHsub hHne,
    fun _ hHcyc hHsub hHne ↦ S.no_nonempty_cycle_subset_symmDiff_C₂ hI hHcyc hHsub hHne⟩

/-- If `I` is nonempty and `S.cycleD I ∆ S.C₁` is not a circuit of `S.N`, then `I` admits a
partition into nonempty subsets `I₁, I₂` with `StrictlyComparable (S.partD₁ I₁) (S.partD₁ I₂)` and
`DisjointOrCoDisjointOn S.C₂ (S.partD₂ I₁) (S.partD₂ I₂)`. -/
theorem lemma_noncircuit_C₁ {I : Finset (Fin t)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    ∃ I₁ I₂ : Finset (Fin t), Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = I ∧ I₁.Nonempty ∧ I₂.Nonempty ∧
      StrictlyComparable (S.partD₁ I₁) (S.partD₁ I₂) ∧
      DisjointOrCoDisjointOn S.C₂ (S.partD₂ I₁) (S.partD₂ I₂) := by
  obtain ⟨I₁, I₂, _, hT⟩ := S.exists_isITriple_of_not_isCircuit hI hnc
  obtain ⟨h1, h2⟩ := hT.relations
  obtain ⟨hdj, hu, hne₁, hne₂, -⟩ := S.isITriple_iff.mp hT
  exact ⟨I₁, I₂, hdj, hu, hne₁, hne₂, h1, h2⟩

/-- Symmetric non-circuit partition for `C₂`: if `I` is nonempty and `S.cycleD I ∆ S.C₂` is not a
circuit of `S.N`, then `I` admits a partition into nonempty subsets `I₁, I₂` with
`StrictlyComparable (S.partD₂ I₁) (S.partD₂ I₂)` and
`DisjointOrCoDisjointOn S.C₁ (S.partD₁ I₁) (S.partD₁ I₂)`. -/
theorem lemma_noncircuit_C₂ {I : Finset (Fin t)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₂)) :
    ∃ I₁ I₂ : Finset (Fin t), Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = I ∧ I₁.Nonempty ∧ I₂.Nonempty ∧
      StrictlyComparable (S.partD₂ I₁) (S.partD₂ I₂) ∧
      DisjointOrCoDisjointOn S.C₁ (S.partD₁ I₁) (S.partD₁ I₂) := by
  have hnc' : ¬ S.swapCircuits.N.IsCircuit (symmDiff (S.swapCircuits.cycleD I) S.swapCircuits.C₁) :=
    by simpa using hnc
  obtain ⟨I₁, I₂, hdj, hu, hne₁, hne₂, h1, h2⟩ := lemma_noncircuit_C₁ S.swapCircuits hI hnc'
  rw [S.swapCircuits_partD₁, S.swapCircuits_partD₁] at h1
  rw [S.swapCircuits_C₂, S.swapCircuits_partD₂, S.swapCircuits_partD₂] at h2
  exact ⟨I₁, I₂, hdj, hu, hne₁, hne₂, h1, h2⟩

private lemma no_nonempty_cycle_subset_symmDiff_C₁_C₂ {I : Finset (Fin t)} (hI : I.Nonempty)
    {H : Set α} (hHcyc : S.N.IsCycle H) (hHsub : H ⊆ S.C₁ ∪ S.C₂) (hHne : H.Nonempty) :
    ¬ H ⊆ symmDiff (symmDiff (S.cycleD I) S.C₁) S.C₂ := by
  intro hsub
  have hcases := S.isCycle_subset_circuits_iff.mp ⟨hHcyc, hHsub⟩
  have hor : S.C₁ ⊆ H ∨ S.C₂ ⊆ H := by
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (not_nonempty_empty hHne)
    · exact Or.inl Subset.rfl
    · exact Or.inr Subset.rfl
    · exact Or.inl subset_union_left
  rcases hor with hC₁H | hC₂H
  · obtain ⟨e, he⟩ := S.partD₁_nonempty hI
    rw [S.partD₁_def, mem_inter_iff] at he
    obtain ⟨heD, heC₁⟩ := he
    have henotC₂ : e ∉ S.C₂ := fun h ↦ S.disjoint_circuits.le_bot ⟨heC₁, h⟩
    have hw := hsub (hC₁H heC₁)
    simp [mem_symmDiff, heD, heC₁, henotC₂] at hw
  · obtain ⟨e, he⟩ := S.partD₂_nonempty hI
    rw [S.partD₂_def, mem_inter_iff] at he
    obtain ⟨heD, heC₂⟩ := he
    have henotC₁ : e ∉ S.C₁ := fun h ↦ S.disjoint_circuits.le_bot ⟨h, heC₂⟩
    have hw := hsub (hC₂H heC₂)
    simp [mem_symmDiff, heD, heC₂, henotC₁] at hw

private lemma strictlyComparable_inter_of_disjoint {D₁ D₂ G₁ G₂ H C C' : Set α}
    (hdjG : Disjoint G₁ G₂) (hdjC : Disjoint C C')
    (hG₁ : G₁ = symmDiff D₁ H) (hG₂ : G₂ = symmDiff D₂ (symmDiff H (symmDiff C C')))
    (hne : D₁ ∩ C ≠ D₂ ∩ C) (hH : H ∩ C = ∅ ∨ H ∩ C = C) :
    StrictlyComparable (D₁ ∩ C) (D₂ ∩ C) := by
  rw [strictlyComparable_iff]
  rcases hH with hHe | hHc
  · left
    refine ssubset_of_subset_of_ne (fun e ⟨heD₁, heC⟩ ↦ ?_) hne
    have hnH : e ∉ H := fun hH ↦ notMem_empty e (hHe ▸ ⟨hH, heC⟩)
    have hnC' : e ∉ C' := fun h ↦ hdjC.le_bot ⟨heC, h⟩
    have heG₁ : e ∈ G₁ := hG₁ ▸ Or.inl ⟨heD₁, hnH⟩
    have hnG₂ : e ∉ G₂ := Disjoint.notMem_of_mem_left hdjG heG₁
    refine ⟨by_contra fun hnD₂ ↦ hnG₂ ?_, heC⟩
    rw [hG₂]
    exact Or.inr ⟨Or.inr ⟨Or.inl ⟨heC, hnC'⟩, hnH⟩, hnD₂⟩
  · right
    refine ssubset_of_subset_of_ne (fun e ⟨heD₂, heC⟩ ↦ ?_) hne.symm
    have heH : e ∈ H := (hHc.symm ▸ heC).1
    have hnC' : e ∉ C' := fun h ↦ hdjC.le_bot ⟨heC, h⟩
    have heG₂ : e ∈ G₂ := by
      rw [hG₂]
      refine Or.inl ⟨heD₂, ?_⟩
      simp [mem_symmDiff, heH, heC, hnC']
    have hnG₁ : e ∉ G₁ := Disjoint.notMem_of_mem_right hdjG heG₂
    exact ⟨by_contra fun hnD₁ ↦ hnG₁ (hG₁ ▸ Or.inr ⟨heH, hnD₁⟩), heC⟩

/-- If `I` is nonempty and `(S.cycleD I ∆ S.C₁) ∆ S.C₂` is not a circuit of `S.N`, then `I` admits
a partition into nonempty subsets `I₁, I₂` such that both `(S.partD₁ I₁, S.partD₁ I₂)` and
`(S.partD₂ I₁, S.partD₂ I₂)` are strictly comparable. -/
theorem lemma_noncircuit_C₁_C₂ {I : Finset (Fin t)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (symmDiff (S.cycleD I) S.C₁) S.C₂)) :
    ∃ I₁ I₂ : Finset (Fin t), Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = I ∧ I₁.Nonempty ∧ I₂.Nonempty ∧
      StrictlyComparable (S.partD₁ I₁) (S.partD₁ I₂) ∧
      StrictlyComparable (S.partD₂ I₁) (S.partD₂ I₂) := by
  classical
  let W := symmDiff (symmDiff (S.cycleD I) S.C₁) S.C₂
  have hWcyc : S.N.IsCycle W :=
    ((S.cycleD_isCycle I).symmDiff S.isCircuit_C₁.isCycle S.isBinary).symmDiff
      S.isCircuit_C₂.isCycle S.isBinary
  have hWX : W ∩ S.setX = S.x '' (I : Set (Fin t)) := by
    have h1 : W ∩ S.setX = S.cycleD I ∩ S.setX := by
      ext e
      simp only [W, mem_inter_iff, mem_symmDiff]
      constructor
      · rintro ⟨hW, heX⟩
        have hn1 : e ∉ S.C₁ := fun h ↦ S.disjoint_C₁_setX.le_bot ⟨h, heX⟩
        have hn2 : e ∉ S.C₂ := fun h ↦ S.disjoint_C₂_setX.le_bot ⟨h, heX⟩
        simp only [hn1, hn2, not_false_eq_true, and_true, false_and, or_false] at hW
        exact ⟨hW, heX⟩
      · rintro ⟨heD, heX⟩
        have hn1 : e ∉ S.C₁ := fun h ↦ S.disjoint_C₁_setX.le_bot ⟨h, heX⟩
        have hn2 : e ∉ S.C₂ := fun h ↦ S.disjoint_C₂_setX.le_bot ⟨h, heX⟩
        exact ⟨Or.inl ⟨Or.inl ⟨heD, hn1⟩, hn2⟩, heX⟩
    rw [h1, S.cycleD_inter_setX]
  have hWne : W.Nonempty := by
    obtain ⟨i, hi⟩ := hI
    have hx : S.x i ∈ W ∩ S.setX := hWX.symm ▸ ⟨i, hi, rfl⟩
    exact ⟨S.x i, hx.1⟩
  obtain ⟨G₁, G₂, hG₁, hG₂, hG₁ne, hG₂ne, hGdj, hGu⟩ :=
    hWcyc.exists_disjoint_isCycle_of_not_isCircuit hWne hnc
  let I₁ : Finset (Fin t) := I.filter fun j ↦ S.x j ∈ G₁
  let I₂ : Finset (Fin t) := I.filter fun j ↦ S.x j ∉ G₁
  have hIdj : Disjoint I₁ I₂ :=
    Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
      (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
  have hIu : I₁ ∪ I₂ = I := by
    ext j
    simp only [Finset.mem_union, I₁, I₂, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hjI ↦ by_cases (fun hj : S.x j ∈ G₁ ↦ Or.inl ⟨hjI, hj⟩) (fun hj ↦ Or.inr ⟨hjI, hj⟩)⟩
  have hUX : (G₁ ∪ G₂) ∩ S.setX = S.x '' (I : Set (Fin t)) := hGu.symm ▸ hWX
  have hGX₁ : G₁ ∩ S.setX = S.cycleD I₁ ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    ext e
    simp only [mem_inter_iff, mem_image, Finset.mem_coe, I₁, Finset.mem_filter]
    constructor
    · rintro ⟨heG₁, heX⟩
      have heU : e ∈ (G₁ ∪ G₂) ∩ S.setX := ⟨Or.inl heG₁, heX⟩
      rw [hUX] at heU
      obtain ⟨j, hjI, rfl⟩ := heU
      exact ⟨j, ⟨hjI, heG₁⟩, rfl⟩
    · rintro ⟨j, ⟨_, hjG₁⟩, rfl⟩
      exact ⟨hjG₁, S.mem_setX_iff.mpr ⟨j, rfl⟩⟩
  have hGX₂ : G₂ ∩ S.setX = S.cycleD I₂ ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    ext e
    simp only [mem_inter_iff, mem_image, Finset.mem_coe, I₂, Finset.mem_filter]
    constructor
    · rintro ⟨heG₂, heX⟩
      have heU : e ∈ (G₁ ∪ G₂) ∩ S.setX := ⟨Or.inr heG₂, heX⟩
      rw [hUX] at heU
      obtain ⟨j, hjI, rfl⟩ := heU
      exact ⟨j, ⟨hjI, Disjoint.notMem_of_mem_right hGdj heG₂⟩, rfl⟩
    · rintro ⟨j, ⟨hjI, hnjG₁⟩, rfl⟩
      have hxU : S.x j ∈ (G₁ ∪ G₂) ∩ S.setX := hUX.symm ▸ ⟨j, hjI, rfl⟩
      exact ⟨hxU.1.resolve_left hnjG₁, S.mem_setX_iff.mpr ⟨j, rfl⟩⟩
  have hI₁ne : I₁.Nonempty := by
    by_contra hI₁e
    rw [Finset.not_nonempty_iff_eq_empty] at hI₁e
    have hG₁X : G₁ ∩ S.setX = ∅ := by rw [hGX₁, hI₁e, S.cycleD_empty, empty_inter]
    have hG₁sub : G₁ ⊆ S.C₁ ∪ S.C₂ := fun e heG₁ ↦
      ((S.setX_def ▸ S.ground_eq) ▸ hG₁.subset_ground heG₁).resolve_right
        fun heX ↦ notMem_empty e (hG₁X ▸ ⟨heG₁, heX⟩)
    exact no_nonempty_cycle_subset_symmDiff_C₁_C₂ S hI hG₁ hG₁sub hG₁ne
      (subset_union_left.trans hGu.subset)
  have hI₂ne : I₂.Nonempty := by
    by_contra hI₂e
    rw [Finset.not_nonempty_iff_eq_empty] at hI₂e
    have hG₂X : G₂ ∩ S.setX = ∅ := by rw [hGX₂, hI₂e, S.cycleD_empty, empty_inter]
    have hG₂sub : G₂ ⊆ S.C₁ ∪ S.C₂ := fun e heG₂ ↦
      ((S.setX_def ▸ S.ground_eq) ▸ hG₂.subset_ground heG₂).resolve_right
        fun heX ↦ notMem_empty e (hG₂X ▸ ⟨heG₂, heX⟩)
    exact no_nonempty_cycle_subset_symmDiff_C₁_C₂ S hI hG₂ hG₂sub hG₂ne
      (subset_union_right.trans hGu.subset)
  let H := symmDiff (S.cycleD I₁) G₁
  have hHcyc : S.N.IsCycle H := (S.cycleD_isCycle I₁).symmDiff hG₁ S.isBinary
  have hHsub : H ⊆ S.C₁ ∪ S.C₂ := by
    intro e heH
    rcases (S.setX_def ▸ S.ground_eq) ▸ hHcyc.subset_ground heH with h12 | heX
    · exact h12
    · exfalso
      have heqX := Set.ext_iff.mp hGX₁ e
      rcases mem_symmDiff.mp heH with ⟨heD₁, hnG₁⟩ | ⟨heG₁, hnD₁⟩
      · exact hnG₁ (heqX.mpr ⟨heD₁, heX⟩).1
      · exact hnD₁ (heqX.mp ⟨heG₁, heX⟩).1
  have hG₁eq : G₁ = symmDiff (S.cycleD I₁) H := (symmDiff_symmDiff_cancel_left _ _).symm
  have hG₂eq : G₂ = symmDiff (S.cycleD I₂) (symmDiff H (symmDiff S.C₁ S.C₂)) := by
    have hG₂' : G₂ = symmDiff G₁ W := by
      rw [← hGdj.symmDiff_eq_sup.trans hGu, symmDiff_symmDiff_cancel_left]
    rw [hG₂', hG₁eq]
    dsimp only [W]
    rw [← hIu, S.cycleD_union_disjoint hIdj]
    ext e
    by_cases h1 : e ∈ S.cycleD I₁ <;> by_cases h2 : e ∈ S.cycleD I₂ <;>
      by_cases hH : e ∈ H <;> by_cases hc1 : e ∈ S.C₁ <;> by_cases hc2 : e ∈ S.C₂ <;>
      simp [mem_symmDiff, h1, h2, hH, hc1, hc2]
  have hIne : I₁ ≠ I₂ :=
    let ⟨a, ha⟩ := hI₁ne; fun heq ↦ Finset.disjoint_left.mp hIdj ha (heq ▸ ha)
  have hHcases := S.isCycle_subset_circuits_iff.mp ⟨hHcyc, hHsub⟩
  refine ⟨I₁, I₂, hIdj, hIu, hI₁ne, hI₂ne, ?_, ?_⟩
  · rw [S.partD₁_def, S.partD₁_def]
    refine strictlyComparable_inter_of_disjoint hGdj S.disjoint_circuits hG₁eq hG₂eq
      (fun heq ↦ hIne (S.partD₁_injective (S.partD₁_def I₁ ▸ S.partD₁_def I₂ ▸ heq))) ?_
    rcases hHcases with hHeq | hHeq | hHeq | hHeq <;> rw [hHeq]
    · exact Or.inl (empty_inter _)
    · exact Or.inr (inter_self _)
    · exact Or.inl S.disjoint_circuits.symm.inter_eq
    · exact Or.inr (inter_eq_right.mpr subset_union_left)
  · rw [S.partD₂_def, S.partD₂_def]
    refine strictlyComparable_inter_of_disjoint hGdj S.disjoint_circuits.symm hG₁eq
      (symmDiff_comm S.C₁ S.C₂ ▸ hG₂eq)
      (fun heq ↦ hIne (S.partD₂_injective (S.partD₂_def I₁ ▸ S.partD₂_def I₂ ▸ heq))) ?_
    rcases hHcases with hHeq | hHeq | hHeq | hHeq <;> rw [hHeq]
    · exact Or.inl (empty_inter _)
    · exact Or.inl S.disjoint_circuits.inter_eq
    · exact Or.inr (inter_self _)
    · exact Or.inr (inter_eq_right.mpr subset_union_right)

end NonCircuitSplitting

/-! ### 6. Uniform Hypergraph Ramsey Theorem and Scenario S1 / Non-Circuit Dichotomy -/

section HypergraphRamseyDichotomy

/-- Multicolor uniform hypergraph Ramsey theorem on `Fin n`: whenever
`Finset.hypergraphRamsey r s ≤ n`, every coloring of the `r`-element subsets of `Fin n` by a finite
palette `κ` admits a color `i : κ` and an `i`-monochromatic subset `S : Finset (Fin n)` of
cardinality `s i`. -/
theorem theorem_hypergraph_ramsey (r : ℕ) {κ : Type*} [Finite κ] (s : κ → ℕ) {n : ℕ}
    (hn : Finset.hypergraphRamsey r s ≤ n)
    (c : {e : Finset (Fin n) // e.card = r} → κ) :
    ∃ (i : κ) (S : Finset (Fin n)), S.card = s i ∧ Finset.IsUniformMono r c i S :=
  Finset.isHypergraphRamsey_iff.mp (Finset.hypergraphRamsey_le_iff.mp hn) c

private lemma exists_mono_subset_of_finset {r s₁ s₂ t : ℕ} {I : Finset (Fin t)}
    (hle : Finset.hypergraphRamsey₂ r s₁ s₂ ≤ I.card)
    (P : Finset (Fin t) → Prop) :
    (∃ A ⊆ I, A.card = s₁ ∧ ∀ J ⊆ A, J.card = r → P J) ∨
      (∃ B ⊆ I, B.card = s₂ ∧ ∀ J ⊆ B, J.card = r → ¬ P J) := by
  classical
  let emb : Fin I.card ↪ Fin t := (I.orderEmbOfFin rfl).toEmbedding
  have hmem_emb : ∀ x : Fin I.card, emb x ∈ I := fun x ↦ I.orderEmbOfFin_mem rfl x
  let c : {e : Finset (Fin I.card) // e.card = r} → Fin 2 :=
    fun e ↦ if P (e.1.map emb) then 0 else 1
  have hR := Finset.hypergraphRamsey₂_le_iff.mp hle
  rcases Finset.isHypergraphRamsey₂_iff.mp hR c with
    ⟨A₀, hA₀card, hA₀mono⟩ | ⟨B₀, hB₀card, hB₀mono⟩
  · left
    refine ⟨A₀.map emb, ?_, (Finset.card_map emb).trans hA₀card, fun J hJA hJr ↦ ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact hmem_emb u
    · let E : Finset (Fin I.card) := A₀.filter fun u ↦ emb u ∈ J
      have hEmap : E.map emb = J := by
        ext x
        simp only [E, Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨u, ⟨_, huJ⟩, hux⟩ ↦ hux ▸ huJ, fun hxJ ↦ ?_⟩
        obtain ⟨u, huA₀, rfl⟩ := Finset.mem_map.mp (hJA hxJ)
        exact ⟨u, ⟨huA₀, hxJ⟩, rfl⟩
      have hEcard : E.card = r := by rw [← Finset.card_map emb, hEmap, hJr]
      have hc0 := Finset.isUniformMono_iff.mp hA₀mono E hEcard (Finset.filter_subset _ A₀)
      dsimp only [c] at hc0
      rw [hEmap] at hc0
      by_contra hnP
      simp [hnP] at hc0
  · right
    refine ⟨B₀.map emb, ?_, (Finset.card_map emb).trans hB₀card, fun J hJB hJr ↦ ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact hmem_emb u
    · let E : Finset (Fin I.card) := B₀.filter fun u ↦ emb u ∈ J
      have hEmap : E.map emb = J := by
        ext x
        simp only [E, Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨u, ⟨_, huJ⟩, hux⟩ ↦ hux ▸ huJ, fun hxJ ↦ ?_⟩
        obtain ⟨u, huB₀, rfl⟩ := Finset.mem_map.mp (hJB hxJ)
        exact ⟨u, ⟨huB₀, hxJ⟩, rfl⟩
      have hEcard : E.card = r := by rw [← Finset.card_map emb, hEmap, hJr]
      have hc1 := Finset.isUniformMono_iff.mp hB₀mono E hEcard (Finset.filter_subset _ B₀)
      dsimp only [c] at hc1
      rw [hEmap] at hc1
      intro hP
      simp [hP] at hc1

/-- Two-stage hypergraph Ramsey circuit forcing: if every `α₁`-subset of `Fin t` contains a
`k`-subset `J` such that `S.cycleD J ∆ S.C₁` is a circuit, and every `α₂`-subset contains a
`k`-subset `J` such that `S.cycleD J ∆ S.C₂` is a circuit, then every subset `I ⊆ Fin t` of size at
least `R^{(k)}(R^{(k)}(α₂, α₂), α₁)` contains an `α₂`-subset `I'' ⊆ I` (non-vacuously containing a
`k`-subset) on which every `k`-subset `J'` makes both `S.cycleD J' ∆ S.C₁` and `S.cycleD J' ∆ S.C₂`
circuits of `S.N`. -/
theorem lemma_ramsey_both_circuits {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)
    (k α₁ α₂ : ℕ)
    (h₁ : ∀ I : Finset (Fin t), α₁ ≤ I.card →
      ∃ J ⊆ I, J.card = k ∧ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₁))
    (h₂ : ∀ I : Finset (Fin t), α₂ ≤ I.card →
      ∃ J ⊆ I, J.card = k ∧ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₂))
    {I : Finset (Fin t)}
    (hI : Finset.hypergraphRamsey₂ k (Finset.hypergraphRamsey₂ k α₂ α₂) α₁ ≤ I.card) :
    ∃ I'' ⊆ I, I''.card = α₂ ∧ (∃ J₀ ⊆ I'', J₀.card = k) ∧
      ∀ J' ⊆ I'', J'.card = k →
        S.N.IsCircuit (symmDiff (S.cycleD J') S.C₁) ∧
        S.N.IsCircuit (symmDiff (S.cycleD J') S.C₂) := by
  rcases exists_mono_subset_of_finset hI
    (fun J ↦ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₁)) with
    ⟨I', hI'sub, hI'card, hI'blue⟩ | ⟨Ired, _, hIred_card, hIred⟩
  · rcases exists_mono_subset_of_finset (le_of_eq hI'card.symm)
      (fun J ↦ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₂)) with
      ⟨I'', hI''sub, hI''card, hI''green⟩ | ⟨Iyel, _, hIyel_card, hIyel⟩
    · obtain ⟨J₀, hJ₀sub, hJ₀card, _⟩ := h₂ I'' (le_of_eq hI''card.symm)
      exact ⟨I'', hI''sub.trans hI'sub, hI''card, ⟨J₀, hJ₀sub, hJ₀card⟩,
        fun J' hJ' hJ'card ↦ ⟨hI'blue J' (hJ'.trans hI''sub) hJ'card, hI''green J' hJ' hJ'card⟩⟩
    · obtain ⟨J, hJsub, hJcard, hJcirc⟩ := h₂ Iyel (le_of_eq hIyel_card.symm)
      exact False.elim (hIyel J hJsub hJcard hJcirc)
  · obtain ⟨J, hJsub, hJcard, hJcirc⟩ := h₁ Ired (le_of_eq hIred_card.symm)
    exact False.elim (hIred J hJsub hJcard hJcirc)

/-- Explicit two-color uniform hypergraph Ramsey threshold
`R^{(k)}(R^{(k)}(k, p), p)` governing the dichotomy between **Scenario S1** and a size-`p`
non-circuit subsystem. -/
noncomputable def ramseyDichotomyBound (k p : ℕ) : ℕ :=
  Finset.hypergraphRamsey₂ k (Finset.hypergraphRamsey₂ k k p) p

/-- Unfolded definition of `ramseyDichotomyBound`. -/
lemma ramseyDichotomyBound_def (k p : ℕ) :
    ramseyDichotomyBound k p = Finset.hypergraphRamsey₂ k (Finset.hypergraphRamsey₂ k k p) p := by
  rfl

/-- Hypergraph Ramsey dichotomy for `ReducedChordSystem`: whenever
`ramseyDichotomyBound k p ≤ t`, either `ScenarioS1 S.N S.C₁ S.C₂ (2 * k)` holds directly in `S.N`
(witnessed by `S.cycleD J` for some `k`-subset `J`), or there exists a reduced subsystem
`S' : ReducedChordSystem α p` (obtained by chord deletion and optional circuit swap) whose matroid
`S'.N ≤m S.N` preserves `{S'.C₁, S'.C₂} = {S.C₁, S.C₂}` and lifts both **Scenario S1** and
**Scenario S2** back to `S`, such that for every `k`-subset `J ⊆ Fin p`,
`S'.cycleD J ∆ S'.C₁` is not a circuit of `S'.N`. -/
theorem exists_scenarioS1_or_noncircuit_subsystem {α : Type*} {t : ℕ}
    (S : ReducedChordSystem α t) (k p : ℕ) (ht : ramseyDichotomyBound k p ≤ t) :
    ScenarioS1 S.N S.C₁ S.C₂ (2 * k) ∨
      ∃ S' : ReducedChordSystem α p,
        S'.N ≤m S.N ∧
        ((S'.C₁ = S.C₁ ∧ S'.C₂ = S.C₂) ∨ (S'.C₁ = S.C₂ ∧ S'.C₂ = S.C₁)) ∧
        S'.C₁.ncard + S'.C₂.ncard = S.C₁.ncard + S.C₂.ncard ∧
        (∀ m : ℕ, ScenarioS1 S'.N S'.C₁ S'.C₂ m → ScenarioS1 S.N S.C₁ S.C₂ m) ∧
        (∀ m : ℕ, ScenarioS2 S'.N S'.C₁ S'.C₂ m → ScenarioS2 S.N S.C₁ S.C₂ m) ∧
        (∀ J : Finset (Fin p), J.card = k → ¬ S'.N.IsCircuit (symmDiff (S'.cycleD J) S'.C₁)) := by
  have huniv : ramseyDichotomyBound k p ≤ (Finset.univ : Finset (Fin t)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using ht
  rw [ramseyDichotomyBound_def] at huniv
  rcases exists_mono_subset_of_finset huniv
    (fun J ↦ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₁)) with
    ⟨Q, _, hQcard, hQblue⟩ | ⟨P₁, _, hP₁card, hP₁red⟩
  · rcases exists_mono_subset_of_finset (le_of_eq hQcard.symm)
      (fun J ↦ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₂)) with
      ⟨J, hJQ, hJcard, hJgreen⟩ | ⟨P₂, _, hP₂card, hP₂yel⟩
    · left
      have hK₁ : S.N.IsCircuit (symmDiff (S.cycleD J) S.C₁) := hQblue J hJQ hJcard
      have hK₂ : S.N.IsCircuit (symmDiff (S.cycleD J) S.C₂) := hJgreen J Finset.Subset.rfl hJcard
      refine scenarioS1_iff.mpr ⟨S.cycleD J, S.cycleD_isCycle J, hK₁, hK₂, ?_⟩
      have hsdiff_eq : S.cycleD J \ (S.C₁ ∪ S.C₂) = S.cycleD J ∩ S.setX := by
        ext e
        simp only [mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨heD, hnC⟩
          have hg := (S.cycleD_isCycle J).subset_ground heD
          rw [S.ground_eq, ← S.setX_def] at hg
          exact ⟨heD, hg.resolve_left hnC⟩
        · rintro ⟨heD, heX⟩
          exact ⟨heD, fun hC ↦ (S.setX_def ▸ S.disjoint_X).le_bot ⟨hC, heX⟩⟩
      rw [hsdiff_eq, S.ncard_cycleD_inter_setX, hJcard]
    · right
      let f₂ : Fin p ↪ Fin t := (P₂.orderEmbOfFin hP₂card).toEmbedding
      let S' : ReducedChordSystem α p := (S.subminor f₂).swapCircuits
      refine ⟨S', S.subminor_isMinor f₂, Or.inr ⟨rfl, rfl⟩, Nat.add_comm _ _,
        fun m hm ↦ S.subminor_scenarioS1 f₂ hm.symm,
        fun m hm ↦ S.subminor_scenarioS2 f₂ hm.symm,
        fun J hJcard hcirc ↦ ?_⟩
      have hcirc' : (S.subminor f₂).N.IsCircuit
          (symmDiff ((S.subminor f₂).cycleD J) (S.subminor f₂).C₂) := by
        simpa [S'] using hcirc
      rw [S.subminor_isCircuit_symmDiff_C₂_iff f₂ J] at hcirc'
      have hJP₂ : J.map f₂ ⊆ P₂ := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
        exact P₂.orderEmbOfFin_mem hP₂card u
      exact hP₂yel (J.map f₂) hJP₂ ((Finset.card_map f₂).trans hJcard) hcirc'
  · right
    let f₁ : Fin p ↪ Fin t := (P₁.orderEmbOfFin hP₁card).toEmbedding
    let S' : ReducedChordSystem α p := S.subminor f₁
    refine ⟨S', S.subminor_isMinor f₁, Or.inl ⟨rfl, rfl⟩, rfl,
      fun m hm ↦ S.subminor_scenarioS1 f₁ hm,
      fun m hm ↦ S.subminor_scenarioS2 f₁ hm,
      fun J hJcard hcirc ↦ ?_⟩
    rw [S.subminor_isCircuit_symmDiff_C₁_iff f₁ J] at hcirc
    have hJP₁ : J.map f₁ ⊆ P₁ := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact P₁.orderEmbOfFin_mem hP₁card u
    exact hP₁red (J.map f₁) hJP₁ ((Finset.card_map f₁).trans hJcard) hcirc

end HypergraphRamseyDichotomy

end Papers.arxiv_2406_13861
