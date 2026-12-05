module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10514.Crashing.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cut Decomposition and Cost Monotonicity for $k$-Crashing

This module formalizes Sections 2.1 and 2.2 of Luo, Jin, and Ye,
*Simple $k$-crashing Plan with a Good Approximation Ratio* (`arXiv:2404.10514`), covering both the
linear-cost setting and the convex-cost extension (Section 2.2, lines 651–657).

## Main definitions

- `AOENetwork.CrashingDecomposition`: the sequence `(N_i, X_i, C_i)` defined in Equations (1)–(2)
  (`main.tex:330-355`) for a $k$-crashing plan `X` under monotone marginal edge costs `margCost`.

## Main results

- `AOENetwork.subDuration_critEdges_step`: Proposition 2, part 1 (`main.tex:360-383`): crashing an
  inclusion-minimal cut `C` of `H^*` reduces the duration of `H^*` by exactly `1`.
- `AOENetwork.exists_cut_next_step`: Proposition 2, part 2 (`main.tex:365, 384-404`): `X_i`
  contains a cut of `N_i^*`.
- `AOENetwork.disjoint_critEdges_revCutEdges` and `AOENetwork.cut_subset_critEdges_step`:
  Proposition 3 (`\label{prop:two-formulas}`, `main.tex:462-473`): `C_{i+1} ∩ RC_i = ∅` and
  `C_i ⊆ N_{i+1}^*`.
- `AOENetwork.exists_cut_subset_upper` and `AOENetwork.exists_cut_subset_lower`:
  Proposition 4 (`\label{prop:contain cut}`, `main.tex:509-606`): both `C_{i+1}^+ ∪ C_i^0 ∪ C_i^+`
  and `C_{i+1}^- ∪ C_i^0 ∪ C_i^-` contain a cut of `N_i^*`.
- `AOENetwork.cutCost_step_le`: Lemma 2 (`\label{lem:cost_i}`, `main.tex:417-419, 616-649`):
  `\cost(C_i) ≤ \cost(C_{i+1})`.
- `AOENetwork.exists_crashingDecomposition`: existence of the full `k`-step decomposition satisfying
  Equations (1)–(2), Proposition 2, Proposition 3, Proposition 4, and Lemma 2.
-/

public section

namespace Papers.arxiv_2404_10514

open scoped NNReal

universe u v

namespace AOENetwork

variable {V : Type u} {E : Type v}

private theorem pathLen_indicatorPlan_eq_card (N : AOENetwork V E) (C : Set E)
    {x y : V} (p : N.DPath x y) :
    N.pathLen (indicatorPlan C) p =
      by classical exact ((N.edgeList p).toFinset.filter (· ∈ C)).card := by
  classical
  rw [N.pathLen_eq_sum_edgeList, ← List.sum_toFinset _ (N.edgeList_nodup p)]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ C <;> simp [he]

private theorem pathLen_indicatorPlan_eq_zero_of_disjoint (N : AOENetwork V E) (C : Set E)
    {x y : V} (p : N.DPath x y) (h : ∀ e ∈ N.edgeList p, e ∉ C) :
    N.pathLen (indicatorPlan C) p = 0 := by
  rw [N.pathLen_indicatorPlan_eq_card]
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact h e (List.mem_toFinset.mp he)

private theorem one_le_pathLen_indicatorPlan_of_mem (N : AOENetwork V E) (C : Set E)
    {x y : V} (p : N.DPath x y) {e : E} (he : e ∈ N.edgeList p) (heC : e ∈ C) :
    1 ≤ N.pathLen (indicatorPlan C) p := by
  rw [N.pathLen_indicatorPlan_eq_card]
  classical
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, heC⟩⟩

private theorem two_le_pathLen_indicatorPlan_of_two_mem (N : AOENetwork V E) (C : Set E)
    {x y : V} (p : N.DPath x y) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (he₁ : e₁ ∈ N.edgeList p) (he₁C : e₁ ∈ C)
    (he₂ : e₂ ∈ N.edgeList p) (he₂C : e₂ ∈ C) :
    2 ≤ N.pathLen (indicatorPlan C) p := by
  rw [N.pathLen_indicatorPlan_eq_card]
  classical
  have hsub : ({e₁, e₂} : Finset E) ⊆ (N.edgeList p).toFinset.filter (· ∈ C) := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₁, he₁C⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₂, he₂C⟩
  have hcard : ({e₁, e₂} : Finset E).card = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

private theorem exists_mem_diff_of_two_le_pathLen_indicatorPlan (N : AOENetwork V E) (C : Set E)
    {x y : V} (p : N.DPath x y) (e₀ : E) (h : 2 ≤ N.pathLen (indicatorPlan C) p) :
    ∃ e ∈ N.edgeList p, e ∈ C \ {e₀} := by
  by_contra hno
  push Not at hno
  rw [N.pathLen_indicatorPlan_eq_card] at h
  classical
  have hsub : (N.edgeList p).toFinset.filter (· ∈ C) ⊆ {e₀} := by
    intro e he
    rw [Finset.mem_filter, List.mem_toFinset] at he
    rw [Finset.mem_singleton]
    by_contra hne
    exact hno e he.1 ⟨he.2, hne⟩
  have hle : ((N.edgeList p).toFinset.filter (· ∈ C)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Proposition 2, part 1 (`main.tex:360-383`): crashing an inclusion-minimal cut `C` of `H^*`
(whose edges all have length `≥ 1`) reduces the duration of `H^*` by *exactly* `1`, so
`d(H^*(C)) + 1 = d(H)`. -/
theorem subDuration_critEdges_step [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (hpath : N.HasSTPath F) {C : Set E}
    (hC : N.IsCut (N.critEdges F len) C)
    (hmin : ∀ C', N.IsCut (N.critEdges F len) C' → C' ⊂ C → False)
    (hlen : ∀ e ∈ C, 1 ≤ len e) :
    N.subDuration (N.critEdges F len) (fun e ↦ len e - indicatorPlan C e) + 1 =
      N.subDuration F len := by
  set F' := N.critEdges F len
  set len' := fun e ↦ len e - indicatorPlan C e
  have hpath' : N.HasSTPath F' := N.hasSTPath_critEdges F len hpath
  rw [isCut_iff] at hC
  obtain ⟨U, hU, rfl⟩ := hC
  have hdec_le : ∀ e, indicatorPlan (N.cutEdges F' U) e ≤ len e := by
    intro e
    by_cases he : e ∈ N.cutEdges F' U
    · rw [indicatorPlan_apply_of_mem he]
      exact hlen e he
    · rw [indicatorPlan_apply_of_notMem he]
      exact Nat.zero_le _
  have hdur_pos : 1 ≤ N.subDuration F len := by
    rw [hasSTPath_iff] at hpath'
    obtain ⟨p, hp⟩ := hpath'
    obtain ⟨e, he, heC⟩ :=
      N.exists_mem_cutEdges_of_path F' U p hp hU.source_mem hU.sink_notMem
    have hpLen := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p hp
    rw [← hpLen, N.pathLen_eq_sum_edgeList]
    exact (hlen e heC).trans (List.le_sum_of_mem (List.mem_map_of_mem he))
  have hle1 : N.subDuration F' len' + 1 ≤ N.subDuration F len := by
    have hsub : N.subDuration F' len' ≤ N.subDuration F len - 1 := by
      apply N.subDuration_le_of_forall F' len' hpath'
      intro p hp
      obtain ⟨e, he, heC⟩ :=
        N.exists_mem_cutEdges_of_path F' U p hp hU.source_mem hU.sink_notMem
      have h1 := N.one_le_pathLen_indicatorPlan_of_mem (N.cutEdges F' U) p he heC
      have hpLen := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p hp
      have hsubp := N.pathLen_sub len (indicatorPlan (N.cutEdges F' U)) p fun e' _ ↦ hdec_le e'
      change N.pathLen (fun e ↦ len e - indicatorPlan (N.cutEdges F' U) e) p ≤ _
      rw [hsubp, hpLen]
      omega
    omega
  by_contra hne
  have hge2 : N.subDuration F' len' + 2 ≤ N.subDuration F len := by omega
  rw [hasSTPath_iff] at hpath'
  obtain ⟨p₀, hp₀⟩ := hpath'
  obtain ⟨e₀, _, he₀C⟩ :=
    N.exists_mem_cutEdges_of_path F' U p₀ hp₀ hU.source_mem hU.sink_notMem
  have hhit : ∀ p : N.STPath, N.UsesOnly F' p →
      ∃ e ∈ N.edgeList p, e ∈ N.cutEdges F' U \ {e₀} := by
    intro p hp
    have hpLen := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p hp
    have hsubp := N.pathLen_sub len (indicatorPlan (N.cutEdges F' U)) p fun e' _ ↦ hdec_le e'
    have hle := N.pathLen_le_subDuration F' len' p hp
    have h2 : 2 ≤ N.pathLen (indicatorPlan (N.cutEdges F' U)) p := by
      change N.pathLen (fun e ↦ len e - indicatorPlan (N.cutEdges F' U) e) p ≤ _ at hle
      omega
    exact N.exists_mem_diff_of_two_le_pathLen_indicatorPlan (N.cutEdges F' U) p e₀ h2
  obtain ⟨C', hC', hC'sub⟩ :=
    N.exists_cut_subset_of_hits_all_paths F' (N.cutEdges F' U \ {e₀}) hhit
  exact hmin C' hC' (Set.ssubset_iff_subset_ne.mpr
    ⟨hC'sub.trans Set.sdiff_subset, fun heq ↦ (hC'sub (heq ▸ he₀C)).2 rfl⟩)

/-- Proposition 2, part 2 (`main.tex:365, 384-404`): if `(F_i, len_i)` has edge lengths
`N.normLen e - used e` with `used e ≤ X e` and duration `d(N) - i` where `i < k` and `X` is a
$k$-crashing plan, then `X_i = X - used` contains a cut of `N_i^*`. -/
theorem exists_cut_next_step [Finite E] (N : AOENetwork V E) {k i : ℕ} (hik : i < k)
    {X used : E → ℕ} (hX : N.IsCrashingPlan k X) (hused : ∀ e, used e ≤ X e)
    (F : Set E) (hFdur : N.subDuration F (fun e ↦ N.normLen e - used e) + i = N.duration) :
    ∃ C, N.IsCut (N.critEdges F (fun e ↦ N.normLen e - used e)) C ∧
      C ⊆ planSupport (fun e ↦ X e - used e) := by
  set len := fun e ↦ N.normLen e - used e
  set rem := fun e ↦ X e - used e
  apply N.exists_cut_subset_of_hits_all_paths (N.critEdges F len) (planSupport rem)
  intro p hp
  by_contra hno
  push Not at hno
  have hsame : N.pathLen (N.applyPlan X).normLen p = N.pathLen len p := by
    rw [N.pathLen_eq_sum_edgeList, N.pathLen_eq_sum_edgeList]
    congr 1
    apply List.map_congr_left
    intro e he
    have hnotpos : ¬ 0 < rem e := by
      have h1 := hno e he
      rwa [mem_planSupport_iff] at h1
    have hrem0 : rem e = 0 := Nat.eq_zero_of_not_pos hnotpos
    have hueq : used e = X e := by
      have hu := hused e
      dsimp only [rem] at hrem0
      omega
    rw [N.applyPlan_normLen_of_valid hX.isValid e, ← hueq]
  have hcrit := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p hp
  have hle : N.pathLen (N.applyPlan X).normLen p ≤ (N.applyPlan X).duration := by
    rw [applyPlan_duration_eq]
    exact N.pathLen_le_subDuration Set.univ (N.applyPlan X).normLen p (N.usesOnly_univ p)
  have hcr := hX.duration_le
  omega

/-- Proposition 3, part (1) (`\label{prop:two-formulas}`, `main.tex:462-468`): no critical edge of
`N_{i+1} = N_i^*(C_i)` lies in `RC_i` (so `C_{i+1} ∩ RC_i = ∅`). -/
theorem disjoint_critEdges_revCutEdges [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (hpath : N.HasSTPath F) {U : Set V} (hU : N.IsSTPartition U)
    (hmin : ∀ C', N.IsCut (N.critEdges F len) C' →
      C' ⊂ N.cutEdges (N.critEdges F len) U → False)
    (hlen : ∀ e ∈ N.cutEdges (N.critEdges F len) U, 1 ≤ len e) :
    Disjoint (N.critEdges (N.critEdges F len)
      (fun e ↦ len e - indicatorPlan (N.cutEdges (N.critEdges F len) U) e))
      (N.revCutEdges (N.critEdges F len) U) := by
  set F' := N.critEdges F len
  set C := N.cutEdges F' U
  set len' := fun e ↦ len e - indicatorPlan C e
  have hstep := N.subDuration_critEdges_step F len hpath (N.isCut_cutEdges F' hU) hmin hlen
  have hdec_le : ∀ e, indicatorPlan C e ≤ len e := by
    intro e
    by_cases he : e ∈ C
    · rw [indicatorPlan_apply_of_mem he]; exact hlen e he
    · rw [indicatorPlan_apply_of_notMem he]; exact Nat.zero_le _
  rw [Set.disjoint_left]
  intro e heCrit heRC
  rw [mem_critEdges_iff] at heCrit
  rw [mem_revCutEdges_iff] at heRC
  obtain ⟨_, p, hpF', hpLen', heMem⟩ := heCrit
  obtain ⟨p₁, p₂, rfl⟩ := N.split_at_edge p heMem
  rw [usesOnly_comp_iff, usesOnly_cons_iff] at hpF'
  obtain ⟨e₁, he₁, he₁C⟩ :=
    N.exists_mem_cutEdges_of_path F' U p₁ hpF'.1.1 hU.source_mem heRC.2.1
  obtain ⟨e₂, he₂, he₂C⟩ :=
    N.exists_mem_cutEdges_of_path F' U p₂ hpF'.2 heRC.2.2 hU.sink_notMem
  set p' : N.STPath := TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₁ ⟨e, rfl, rfl⟩) p₂
  have hnd := N.edgeList_nodup p'
  rw [edgeList_comp, edgeList_cons] at hnd
  have hne : e₁ ≠ e₂ := by
    intro heq
    subst heq
    have hdisj := List.nodup_append.mp hnd
    exact hdisj.2.2 e₁ (List.mem_append_left _ he₁) e₁ he₂ rfl
  have he₁p : e₁ ∈ N.edgeList p' := by
    rw [edgeList_comp, edgeList_cons]
    exact List.mem_append_left _ (List.mem_append_left _ he₁)
  have he₂p : e₂ ∈ N.edgeList p' := by
    rw [edgeList_comp, edgeList_cons]
    exact List.mem_append_right _ he₂
  have h2 := N.two_le_pathLen_indicatorPlan_of_two_mem C p' hne he₁p he₁C he₂p he₂C
  have hpLen := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p'
    ((N.usesOnly_comp_iff F' _ _).mpr ⟨(N.usesOnly_cons_iff F' _ _).mpr hpF'.1, hpF'.2⟩)
  have hle_ind : N.pathLen (indicatorPlan C) p' ≤ N.subDuration F len :=
    hpLen ▸ N.pathLen_mono hdec_le p'
  have hsub := N.pathLen_sub len (indicatorPlan C) p' fun e' _ ↦ hdec_le e'
  have hpLen'' : N.pathLen (fun e ↦ len e - indicatorPlan C e) p' = N.subDuration F' len' := hpLen'
  rw [hsub, hpLen] at hpLen''
  have hstep' : N.subDuration F' len' + 1 = N.subDuration F len := hstep
  omega

/-- Proposition 3, part (2) (`\label{prop:two-formulas}`, `main.tex:462-473`): every edge of the
minimal cut `C_i` remains critical in `N_{i+1} = N_i^*(C_i)` (`C_i ⊆ N_{i+1}^*`). -/
theorem cut_subset_critEdges_step [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (hpath : N.HasSTPath F) {C : Set E}
    (hC : N.IsCut (N.critEdges F len) C)
    (hmin : ∀ C', N.IsCut (N.critEdges F len) C' → C' ⊂ C → False)
    (hlen : ∀ e ∈ C, 1 ≤ len e) :
    C ⊆ N.critEdges (N.critEdges F len) (fun e ↦ len e - indicatorPlan C e) := by
  set F' := N.critEdges F len
  set len' := fun e ↦ len e - indicatorPlan C e
  have hstep := N.subDuration_critEdges_step F len hpath hC hmin hlen
  rw [isCut_iff] at hC
  obtain ⟨U, hU, rfl⟩ := hC
  have hdec_le : ∀ e, indicatorPlan (N.cutEdges F' U) e ≤ len e := by
    intro e
    by_cases he : e ∈ N.cutEdges F' U
    · rw [indicatorPlan_apply_of_mem he]; exact hlen e he
    · rw [indicatorPlan_apply_of_notMem he]; exact Nat.zero_le _
  intro e₀ he₀C
  by_contra hnotCrit
  have hhit : ∀ p : N.STPath, N.UsesOnly F' p →
      ∃ e ∈ N.edgeList p, e ∈ N.cutEdges F' U \ {e₀} := by
    intro p hp
    by_cases he₀p : e₀ ∈ N.edgeList p
    · have hlt : N.pathLen len' p < N.subDuration F' len' := by
        have hle := N.pathLen_le_subDuration F' len' p hp
        by_contra hge
        have heq : N.pathLen len' p = N.subDuration F' len' := by omega
        apply hnotCrit
        rw [mem_critEdges_iff]
        exact ⟨((N.mem_cutEdges_iff F' U e₀).mp he₀C).1, p, hp, heq, he₀p⟩
      have hpLen := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p hp
      have hsub := N.pathLen_sub len (indicatorPlan (N.cutEdges F' U)) p fun e' _ ↦ hdec_le e'
      have h2 : 2 ≤ N.pathLen (indicatorPlan (N.cutEdges F' U)) p := by
        change N.pathLen (fun e ↦ len e - indicatorPlan (N.cutEdges F' U) e) p < _ at hlt
        rw [hsub, hpLen] at hlt
        have hstep' : N.subDuration F' len' + 1 = N.subDuration F len := hstep
        omega
      exact N.exists_mem_diff_of_two_le_pathLen_indicatorPlan (N.cutEdges F' U) p e₀ h2
    · obtain ⟨e, he, heC⟩ :=
        N.exists_mem_cutEdges_of_path F' U p hp hU.source_mem hU.sink_notMem
      exact ⟨e, he, heC, fun h ↦ he₀p (h ▸ he)⟩
  obtain ⟨C', hC', hC'sub⟩ :=
    N.exists_cut_subset_of_hits_all_paths F' (N.cutEdges F' U \ {e₀}) hhit
  exact hmin C' hC' (Set.ssubset_iff_subset_ne.mpr
    ⟨hC'sub.trans Set.sdiff_subset, fun heq ↦ (hC'sub (heq ▸ he₀C)).2 rfl⟩)

/-- Helper for Proposition 4, part 1 (Claim (2), `main.tex:532, 538`): for any edge `e_a` in a
minimal cut `C_i` of `N_i^*`, there is a path in `N_i^*` from `source` to `src e_a` avoiding `C_i`.
-/
private theorem exists_prefix_disjoint_cut (N : AOENetwork V E) (F' : Set E)
    {U : Set V} (hU : N.IsSTPartition U)
    (hmin : ∀ C', N.IsCut F' C' → C' ⊂ N.cutEdges F' U → False)
    {e₀ : E} (he₀C : e₀ ∈ N.cutEdges F' U) :
    ∃ p : N.DPath N.source (N.src e₀),
      N.UsesOnly F' p ∧ ∀ e ∈ N.edgeList p, e ∉ N.cutEdges F' U := by
  by_contra hno
  push Not at hno
  have hhit : ∀ q : N.STPath, N.UsesOnly F' q →
      ∃ e ∈ N.edgeList q, e ∈ N.cutEdges F' U \ {e₀} := by
    intro q hq
    by_cases he₀q : e₀ ∈ N.edgeList q
    · obtain ⟨q₁, q₂, rfl⟩ := N.split_at_edge q he₀q
      rw [usesOnly_comp_iff, usesOnly_cons_iff] at hq
      obtain ⟨e, he, heC⟩ := hno q₁ hq.1.1
      have hnd :=
        N.edgeList_nodup (TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons q₁ ⟨e₀, rfl, rfl⟩) q₂)
      rw [edgeList_comp, edgeList_cons] at hnd
      have hne : e ≠ e₀ := by
        intro heq
        subst heq
        have hdisj := List.nodup_append.mp (List.nodup_append.mp hnd).1
        exact hdisj.2.2 e he e (List.mem_singleton_self _) rfl
      refine ⟨e, ?_, heC, hne⟩
      rw [edgeList_comp, edgeList_cons]
      exact List.mem_append_left _ (List.mem_append_left _ he)
    · obtain ⟨e, he, heC⟩ :=
        N.exists_mem_cutEdges_of_path F' U q hq hU.source_mem hU.sink_notMem
      exact ⟨e, he, heC, fun h ↦ he₀q (h ▸ he)⟩
  obtain ⟨C', hC', hC'sub⟩ :=
    N.exists_cut_subset_of_hits_all_paths F' (N.cutEdges F' U \ {e₀}) hhit
  exact hmin C' hC' (Set.ssubset_iff_subset_ne.mpr
    ⟨hC'sub.trans Set.sdiff_subset, fun heq ↦ (hC'sub (heq ▸ he₀C)).2 rfl⟩)

/-- Helper for Proposition 4, part 2 (Claim (2), `main.tex:581, 587`): for any edge `e_b` in a
minimal cut `C_i` of `N_i^*`, there is a path in `N_i^*` from `tgt e_b` to `sink` avoiding `C_i`. -/
private theorem exists_suffix_disjoint_cut (N : AOENetwork V E) (F' : Set E)
    {U : Set V} (hU : N.IsSTPartition U)
    (hmin : ∀ C', N.IsCut F' C' → C' ⊂ N.cutEdges F' U → False)
    {e₀ : E} (he₀C : e₀ ∈ N.cutEdges F' U) :
    ∃ p : N.DPath (N.tgt e₀) N.sink,
      N.UsesOnly F' p ∧ ∀ e ∈ N.edgeList p, e ∉ N.cutEdges F' U := by
  by_contra hno
  push Not at hno
  have hhit : ∀ q : N.STPath, N.UsesOnly F' q →
      ∃ e ∈ N.edgeList q, e ∈ N.cutEdges F' U \ {e₀} := by
    intro q hq
    by_cases he₀q : e₀ ∈ N.edgeList q
    · obtain ⟨q₁, q₂, rfl⟩ := N.split_at_edge q he₀q
      rw [usesOnly_comp_iff, usesOnly_cons_iff] at hq
      obtain ⟨e, he, heC⟩ := hno q₂ hq.2
      have hnd :=
        N.edgeList_nodup (TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons q₁ ⟨e₀, rfl, rfl⟩) q₂)
      rw [edgeList_comp, edgeList_cons] at hnd
      have hne : e ≠ e₀ := by
        intro heq
        subst heq
        have hdisj := List.nodup_append.mp hnd
        exact hdisj.2.2 e (List.mem_append_right _ (List.mem_singleton_self _)) e he rfl
      refine ⟨e, ?_, heC, hne⟩
      rw [edgeList_comp, edgeList_cons]
      exact List.mem_append_right _ he
    · obtain ⟨e, he, heC⟩ :=
        N.exists_mem_cutEdges_of_path F' U q hq hU.source_mem hU.sink_notMem
      exact ⟨e, he, heC, fun h ↦ he₀q (h ▸ he)⟩
  obtain ⟨C', hC', hC'sub⟩ :=
    N.exists_cut_subset_of_hits_all_paths F' (N.cutEdges F' U \ {e₀}) hhit
  exact hmin C' hC' (Set.ssubset_iff_subset_ne.mpr
    ⟨hC'sub.trans Set.sdiff_subset, fun heq ↦ (hC'sub (heq ▸ he₀C)).2 rfl⟩)

private theorem pathLen_crit_of_unit_hit [Finite E] (N : AOENetwork V E) (F C₁ : Set E)
    (len : E → ℕ) (hlen : ∀ e ∈ C₁, 1 ≤ len e)
    (hstep : N.subDuration (N.critEdges F len) (fun e ↦ len e - indicatorPlan C₁ e) + 1 =
      N.subDuration F len)
    {q : N.STPath} (hqF₁ : N.UsesOnly (N.critEdges F len) q)
    (hqInd : N.pathLen (indicatorPlan C₁) q = 1) :
    N.pathLen (fun e ↦ len e - indicatorPlan C₁ e) q =
      N.subDuration (N.critEdges F len) (fun e ↦ len e - indicatorPlan C₁ e) := by
  have hdec_le : ∀ e, indicatorPlan C₁ e ≤ len e := fun e ↦ by
    by_cases he : e ∈ C₁
    · rw [indicatorPlan_apply_of_mem he]; exact hlen e he
    · rw [indicatorPlan_apply_of_notMem he]; exact Nat.zero_le _
  have hqLen := N.pathLen_eq_subDuration_of_usesOnly_critEdges F len q hqF₁
  have hsub := N.pathLen_sub len (indicatorPlan C₁) q fun e' _ ↦ hdec_le e'
  rw [hsub, hqLen, hqInd]
  omega

/-- Proposition 4, part 1 (`\label{prop:contain cut}`, `main.tex:511, 517-555`):
`C_{i+1}^+ ∪ C_i^0 ∪ C_i^+` contains a cut of `N_i^*`. -/
theorem exists_cut_subset_upper [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (hpath : N.HasSTPath F)
    {U₁ U₂ : Set V} (hU₁ : N.IsSTPartition U₁) (hU₂ : N.IsSTPartition U₂)
    (hmin : ∀ C', N.IsCut (N.critEdges F len) C' →
      C' ⊂ N.cutEdges (N.critEdges F len) U₁ → False)
    (hlen : ∀ e ∈ N.cutEdges (N.critEdges F len) U₁, 1 ≤ len e) :
    let F₁ := N.critEdges F len
    let C₁ := N.cutEdges F₁ U₁
    let len₂ := fun e ↦ len e - indicatorPlan C₁ e
    let F₂ := N.critEdges F₁ len₂
    let C₂ := N.cutEdges F₂ U₂
    ∃ K, N.IsCut F₁ K ∧
      K ⊆ (C₂ ∩ N.sinkPartEdges F₁ U₁) ∪ (C₁ ∩ C₂) ∪ (C₁ ∩ N.sinkPartEdges F₂ U₂) := by
  intro F₁ C₁ len₂ F₂ C₂
  set C₂p := C₂ ∩ N.sinkPartEdges F₁ U₁
  set C₁0 := C₁ ∩ C₂
  set C₁p := C₁ ∩ N.sinkPartEdges F₂ U₂
  set C₁m := C₁ ∩ N.sourcePartEdges F₂ U₂
  set C₁R := C₁ ∩ N.revCutEdges F₂ U₂
  have hstep := N.subDuration_critEdges_step F len hpath (N.isCut_cutEdges F₁ hU₁) hmin hlen
  have hC₁subF₂ : C₁ ⊆ F₂ :=
    N.cut_subset_critEdges_step F len hpath (N.isCut_cutEdges F₁ hU₁) hmin hlen
  apply N.exists_cut_subset_of_hits_all_paths F₁ (C₂p ∪ C₁0 ∪ C₁p)
  intro p hp
  by_cases hhit0p : ∃ e ∈ N.edgeList p, e ∈ C₁0 ∪ C₁p
  · obtain ⟨e, he, hmem⟩ := hhit0p
    rcases hmem with h0 | hp'
    · exact ⟨e, he, Or.inl (Or.inr h0)⟩
    · exact ⟨e, he, Or.inr hp'⟩
  · push Not at hhit0p
    have hhit_mR : ∃ e ∈ N.edgeList p, e ∈ C₁m ∪ C₁R := by
      obtain ⟨e, he, heC₁⟩ :=
        N.exists_mem_cutEdges_of_path F₁ U₁ p hp hU₁.source_mem hU₁.sink_notMem
      have heF₂ : e ∈ F₂ := hC₁subF₂ heC₁
      by_cases htgt : N.tgt e ∈ U₂
      · by_cases hsrc : N.src e ∈ U₂
        · exact ⟨e, he, Or.inl ⟨heC₁, (N.mem_sourcePartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩⟩
        · exact ⟨e, he, Or.inr ⟨heC₁, (N.mem_revCutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩⟩
      · by_cases hsrc : N.src e ∈ U₂
        · exact absurd (Or.inl ⟨heC₁, (N.mem_cutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
            (hhit0p e he)
        · exact absurd (Or.inr ⟨heC₁, (N.mem_sinkPartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
            (hhit0p e he)
    obtain ⟨ea, p₁, p₂, hea, hpEq, hp₂disj_mR⟩ := N.split_at_last_mem p (C₁m ∪ C₁R) hhit_mR
    have heaC₁ : ea ∈ C₁ := by rcases hea with h | h <;> exact h.1
    have hea_tgt : N.tgt ea ∈ U₂ := by
      rcases hea with h | h
      · exact ((N.mem_sourcePartEdges_iff F₂ U₂ ea).mp h.2).2.2
      · exact ((N.mem_revCutEdges_iff F₂ U₂ ea).mp h.2).2.2
    have hp' := hp
    rw [hpEq, usesOnly_comp_iff, usesOnly_cons_iff] at hp'
    have hp₂F₁ : N.UsesOnly F₁ p₂ := hp'.2
    have hp₂disjC₁ : ∀ e ∈ N.edgeList p₂, e ∉ C₁ := by
      intro e he heC₁
      have hep : e ∈ N.edgeList p := by
        rw [hpEq, edgeList_comp, edgeList_cons]; exact List.mem_append_right _ he
      have heF₂ : e ∈ F₂ := hC₁subF₂ heC₁
      by_cases htgt : N.tgt e ∈ U₂
      · by_cases hsrc : N.src e ∈ U₂
        · exact hp₂disj_mR e he
            (Or.inl ⟨heC₁, (N.mem_sourcePartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
        · exact hp₂disj_mR e he
            (Or.inr ⟨heC₁, (N.mem_revCutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
      · by_cases hsrc : N.src e ∈ U₂
        · exact hhit0p e hep
            (Or.inl ⟨heC₁, (N.mem_cutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
        · exact hhit0p e hep
            (Or.inr ⟨heC₁, (N.mem_sinkPartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
    have hclaim1 : N.UsesOnly (N.sinkPartEdges F₁ U₁) p₂ :=
      (N.path_in_sinkPart_of_disjoint_cut F₁ U₁ p₂ hp₂F₁ hU₁.sink_notMem hp₂disjC₁).2
    obtain ⟨p_neg, hp_negF₁, hp_neg_disj⟩ :=
      N.exists_prefix_disjoint_cut F₁ hU₁ hmin heaC₁
    let q : N.STPath := TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p_neg ⟨ea, rfl, rfl⟩) p₂
    have hqF₁ : N.UsesOnly F₁ q :=
      (N.usesOnly_comp_iff F₁ _ _).mpr
        ⟨(N.usesOnly_cons_iff F₁ _ _).mpr ⟨hp_negF₁, ((N.mem_cutEdges_iff F₁ U₁ ea).mp heaC₁).1⟩,
          hp₂F₁⟩
    have hqInd : N.pathLen (indicatorPlan C₁) q = 1 := by
      rw [pathLen_comp, pathLen_cons]
      rw [N.pathLen_indicatorPlan_eq_zero_of_disjoint C₁ p_neg hp_neg_disj]
      rw [N.pathLen_indicatorPlan_eq_zero_of_disjoint C₁ p₂ hp₂disjC₁]
      simp [heaC₁]
    have hqCrit : N.pathLen len₂ q = N.subDuration F₁ len₂ :=
      N.pathLen_crit_of_unit_hit F C₁ len hlen hstep hqF₁ hqInd
    have hp₂F₂ : N.UsesOnly F₂ p₂ := by
      rw [usesOnly_iff]
      intro e he
      rw [mem_critEdges_iff]
      refine ⟨hp₂F₁.mem he, q, hqF₁, hqCrit, ?_⟩
      change e ∈ N.edgeList
        (TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p_neg ⟨ea, rfl, rfl⟩) p₂)
      rw [edgeList_comp]
      exact List.mem_append_right _ he
    obtain ⟨f, hf, hfC₂⟩ :=
      N.exists_mem_cutEdges_of_path F₂ U₂ p₂ hp₂F₂ hea_tgt hU₂.sink_notMem
    have hfp : f ∈ N.edgeList p := by
      rw [hpEq, edgeList_comp]; exact List.mem_append_right _ hf
    exact ⟨f, hfp, Or.inl (Or.inl ⟨hfC₂, hclaim1.mem hf⟩)⟩

/-- Proposition 4, part 2 (`\label{prop:contain cut}`, `main.tex:513, 566-604`):
`C_{i+1}^- ∪ C_i^0 ∪ C_i^-` contains a cut of `N_i^*`. -/
theorem exists_cut_subset_lower [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (hpath : N.HasSTPath F)
    {U₁ U₂ : Set V} (hU₁ : N.IsSTPartition U₁) (hU₂ : N.IsSTPartition U₂)
    (hmin : ∀ C', N.IsCut (N.critEdges F len) C' →
      C' ⊂ N.cutEdges (N.critEdges F len) U₁ → False)
    (hlen : ∀ e ∈ N.cutEdges (N.critEdges F len) U₁, 1 ≤ len e) :
    let F₁ := N.critEdges F len
    let C₁ := N.cutEdges F₁ U₁
    let len₂ := fun e ↦ len e - indicatorPlan C₁ e
    let F₂ := N.critEdges F₁ len₂
    let C₂ := N.cutEdges F₂ U₂
    ∃ K, N.IsCut F₁ K ∧
      K ⊆ (C₂ ∩ N.sourcePartEdges F₁ U₁) ∪ (C₁ ∩ C₂) ∪ (C₁ ∩ N.sourcePartEdges F₂ U₂) := by
  intro F₁ C₁ len₂ F₂ C₂
  set C₂m := C₂ ∩ N.sourcePartEdges F₁ U₁
  set C₁0 := C₁ ∩ C₂
  set C₁m := C₁ ∩ N.sourcePartEdges F₂ U₂
  set C₁p := C₁ ∩ N.sinkPartEdges F₂ U₂
  set C₁R := C₁ ∩ N.revCutEdges F₂ U₂
  have hstep := N.subDuration_critEdges_step F len hpath (N.isCut_cutEdges F₁ hU₁) hmin hlen
  have hC₁subF₂ : C₁ ⊆ F₂ :=
    N.cut_subset_critEdges_step F len hpath (N.isCut_cutEdges F₁ hU₁) hmin hlen
  apply N.exists_cut_subset_of_hits_all_paths F₁ (C₂m ∪ C₁0 ∪ C₁m)
  intro p hp
  by_cases hhit0m : ∃ e ∈ N.edgeList p, e ∈ C₁0 ∪ C₁m
  · obtain ⟨e, he, hmem⟩ := hhit0m
    rcases hmem with h0 | hm
    · exact ⟨e, he, Or.inl (Or.inr h0)⟩
    · exact ⟨e, he, Or.inr hm⟩
  · push Not at hhit0m
    have hhit_pR : ∃ e ∈ N.edgeList p, e ∈ C₁p ∪ C₁R := by
      obtain ⟨e, he, heC₁⟩ :=
        N.exists_mem_cutEdges_of_path F₁ U₁ p hp hU₁.source_mem hU₁.sink_notMem
      have heF₂ : e ∈ F₂ := hC₁subF₂ heC₁
      by_cases hsrc : N.src e ∈ U₂
      · by_cases htgt : N.tgt e ∈ U₂
        · exact absurd (Or.inr ⟨heC₁, (N.mem_sourcePartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
            (hhit0m e he)
        · exact absurd (Or.inl ⟨heC₁, (N.mem_cutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
            (hhit0m e he)
      · by_cases htgt : N.tgt e ∈ U₂
        · exact ⟨e, he, Or.inr ⟨heC₁, (N.mem_revCutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩⟩
        · exact ⟨e, he, Or.inl ⟨heC₁, (N.mem_sinkPartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩⟩
    obtain ⟨eb, p₁, p₂, heb, hpEq, hp₁disj_pR⟩ := N.split_at_first_mem p (C₁p ∪ C₁R) hhit_pR
    have hebC₁ : eb ∈ C₁ := by rcases heb with h | h <;> exact h.1
    have heb_src : N.src eb ∉ U₂ := by
      rcases heb with h | h
      · exact ((N.mem_sinkPartEdges_iff F₂ U₂ eb).mp h.2).2.1
      · exact ((N.mem_revCutEdges_iff F₂ U₂ eb).mp h.2).2.1
    have hp' := hp
    rw [hpEq, usesOnly_comp_iff, usesOnly_cons_iff] at hp'
    have hp₁F₁ : N.UsesOnly F₁ p₁ := hp'.1.1
    have hp₁disjC₁ : ∀ e ∈ N.edgeList p₁, e ∉ C₁ := by
      intro e he heC₁
      have hep : e ∈ N.edgeList p := by
        rw [hpEq, edgeList_comp, edgeList_cons]
        exact List.mem_append_left _ (List.mem_append_left _ he)
      have heF₂ : e ∈ F₂ := hC₁subF₂ heC₁
      by_cases hsrc : N.src e ∈ U₂
      · by_cases htgt : N.tgt e ∈ U₂
        · exact hhit0m e hep
            (Or.inr ⟨heC₁, (N.mem_sourcePartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
        · exact hhit0m e hep
            (Or.inl ⟨heC₁, (N.mem_cutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
      · by_cases htgt : N.tgt e ∈ U₂
        · exact hp₁disj_pR e he
            (Or.inr ⟨heC₁, (N.mem_revCutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
        · exact hp₁disj_pR e he
            (Or.inl ⟨heC₁, (N.mem_sinkPartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hsrc, htgt⟩⟩)
    have hclaim1 : N.UsesOnly (N.sourcePartEdges F₁ U₁) p₁ :=
      (N.path_in_sourcePart_of_disjoint_cut F₁ U₁ p₁ hp₁F₁ hU₁.source_mem hp₁disjC₁).2
    obtain ⟨p_pos, hp_posF₁, hp_pos_disj⟩ :=
      N.exists_suffix_disjoint_cut F₁ hU₁ hmin hebC₁
    let q : N.STPath := TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₁ ⟨eb, rfl, rfl⟩) p_pos
    have hqF₁ : N.UsesOnly F₁ q :=
      (N.usesOnly_comp_iff F₁ _ _).mpr
        ⟨(N.usesOnly_cons_iff F₁ _ _).mpr ⟨hp₁F₁, ((N.mem_cutEdges_iff F₁ U₁ eb).mp hebC₁).1⟩,
          hp_posF₁⟩
    have hqInd : N.pathLen (indicatorPlan C₁) q = 1 := by
      rw [pathLen_comp, pathLen_cons]
      rw [N.pathLen_indicatorPlan_eq_zero_of_disjoint C₁ p₁ hp₁disjC₁]
      rw [N.pathLen_indicatorPlan_eq_zero_of_disjoint C₁ p_pos hp_pos_disj]
      simp [hebC₁]
    have hqCrit : N.pathLen len₂ q = N.subDuration F₁ len₂ :=
      N.pathLen_crit_of_unit_hit F C₁ len hlen hstep hqF₁ hqInd
    have hp₁F₂ : N.UsesOnly F₂ p₁ := by
      rw [usesOnly_iff]
      intro e he
      rw [mem_critEdges_iff]
      refine ⟨hp₁F₁.mem he, q, hqF₁, hqCrit, ?_⟩
      change e ∈ N.edgeList
        (TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₁ ⟨eb, rfl, rfl⟩) p_pos)
      rw [edgeList_comp, edgeList_cons]
      exact List.mem_append_left _ (List.mem_append_left _ he)
    obtain ⟨f, hf, hfC₂⟩ :=
      N.exists_mem_cutEdges_of_path F₂ U₂ p₁ hp₁F₂ hU₂.source_mem heb_src
    have hfp : f ∈ N.edgeList p := by
      rw [hpEq, edgeList_comp, edgeList_cons]
      exact List.mem_append_left _ (List.mem_append_left _ hf)
    exact ⟨f, hfp, Or.inl (Or.inl ⟨hfC₂, hclaim1.mem hf⟩)⟩

/-- Lemma 2 (`\label{lem:cost_i}`, `main.tex:417-419, 616-649`), one-step form valid for both
linear and convex marginal costs: `edgeSetCost w₁ C₁ ≤ edgeSetCost w₂ C₂` whenever `w₁ ≤ w₂`. -/
theorem cutCost_step_le [Fintype E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (hpath : N.HasSTPath F) {avail₁ : Set E} {w₁ w₂ : E → ℝ≥0} (hw : ∀ e, w₁ e ≤ w₂ e)
    {U₁ U₂ : Set V} (hU₁ : N.IsSTPartition U₁) (hU₂ : N.IsSTPartition U₂)
    (hmin₁ : N.IsMinCut (N.critEdges F len) avail₁ w₁ (N.cutEdges (N.critEdges F len) U₁))
    (hlen : ∀ e ∈ N.cutEdges (N.critEdges F len) U₁, 1 ≤ len e)
    (hC₂av : N.cutEdges (N.critEdges (N.critEdges F len)
      (fun e ↦ len e - indicatorPlan (N.cutEdges (N.critEdges F len) U₁) e)) U₂ ⊆ avail₁) :
    edgeSetCost w₁ (N.cutEdges (N.critEdges F len) U₁) ≤
      edgeSetCost w₂ (N.cutEdges (N.critEdges (N.critEdges F len)
        (fun e ↦ len e - indicatorPlan (N.cutEdges (N.critEdges F len) U₁) e)) U₂) := by
  set F₁ := N.critEdges F len
  set C₁ := N.cutEdges F₁ U₁
  set len₂ := fun e ↦ len e - indicatorPlan C₁ e
  set F₂ := N.critEdges F₁ len₂
  set C₂ := N.cutEdges F₂ U₂
  set C₂p := C₂ ∩ N.sinkPartEdges F₁ U₁
  set C₂m := C₂ ∩ N.sourcePartEdges F₁ U₁
  set C₁0 := C₁ ∩ C₂
  set C₁p := C₁ ∩ N.sinkPartEdges F₂ U₂
  set C₁m := C₁ ∩ N.sourcePartEdges F₂ U₂
  set C₁R := C₁ ∩ N.revCutEdges F₂ U₂
  have hC₁subF₂ : C₁ ⊆ F₂ :=
    N.cut_subset_critEdges_step F len hpath (N.isCut_cutEdges F₁ hU₁) hmin₁.minimal hlen
  have hdisjRC : Disjoint F₂ (N.revCutEdges F₁ U₁) :=
    N.disjoint_critEdges_revCutEdges F len hpath hU₁ hmin₁.minimal hlen
  have hC₁part : C₁ = ((C₁p ∪ C₁0) ∪ C₁m) ∪ C₁R := by
    ext e
    constructor
    · intro he
      have heF₂ : e ∈ F₂ := hC₁subF₂ he
      by_cases hs : N.src e ∈ U₂
      · by_cases ht : N.tgt e ∈ U₂
        · exact Or.inl (Or.inr ⟨he, (N.mem_sourcePartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hs, ht⟩⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨he, (N.mem_cutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hs, ht⟩⟩))
      · by_cases ht : N.tgt e ∈ U₂
        · exact Or.inr ⟨he, (N.mem_revCutEdges_iff F₂ U₂ e).mpr ⟨heF₂, hs, ht⟩⟩
        · exact Or.inl (Or.inl (Or.inl
            ⟨he, (N.mem_sinkPartEdges_iff F₂ U₂ e).mpr ⟨heF₂, hs, ht⟩⟩))
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hC₂part : C₂ = (C₂p ∪ C₁0) ∪ C₂m := by
    ext e
    constructor
    · intro he
      have heF₂ : e ∈ F₂ := ((N.mem_cutEdges_iff F₂ U₂ e).mp he).1
      have heF₁ : e ∈ F₁ := (N.critEdges_subset F₁ len₂) heF₂
      by_cases hs : N.src e ∈ U₁
      · by_cases ht : N.tgt e ∈ U₁
        · exact Or.inr ⟨he, (N.mem_sourcePartEdges_iff F₁ U₁ e).mpr ⟨heF₁, hs, ht⟩⟩
        · exact Or.inl (Or.inr ⟨(N.mem_cutEdges_iff F₁ U₁ e).mpr ⟨heF₁, hs, ht⟩, he⟩)
      · by_cases ht : N.tgt e ∈ U₁
        · exact absurd ((N.mem_revCutEdges_iff F₁ U₁ e).mpr ⟨heF₁, hs, ht⟩)
            (Set.disjoint_left.mp hdisjRC heF₂)
        · exact Or.inl (Or.inl ⟨he, (N.mem_sinkPartEdges_iff F₁ U₁ e).mpr ⟨heF₁, hs, ht⟩⟩)
    · rintro ((h | h) | h)
      · exact h.1
      · exact h.2
      · exact h.1
  have hC₁_cost : edgeSetCost w₁ C₁ =
      edgeSetCost w₁ C₁p + edgeSetCost w₁ C₁0 + edgeSetCost w₁ C₁m + edgeSetCost w₁ C₁R := by
    rw [hC₁part]
    rw [edgeSetCost_union_of_disjoint, edgeSetCost_union_of_disjoint, edgeSetCost_union_of_disjoint]
    · rw [Set.disjoint_left]
      intro e h1 h2
      exact ((N.mem_sinkPartEdges_iff F₂ U₂ e).mp h1.2).2.1
        ((N.mem_cutEdges_iff F₂ U₂ e).mp h2.2).2.1
    · rw [Set.disjoint_left]
      rintro e (h1 | h1) h2
      · exact ((N.mem_sinkPartEdges_iff F₂ U₂ e).mp h1.2).2.1
          ((N.mem_sourcePartEdges_iff F₂ U₂ e).mp h2.2).2.1
      · exact ((N.mem_cutEdges_iff F₂ U₂ e).mp h1.2).2.2
          ((N.mem_sourcePartEdges_iff F₂ U₂ e).mp h2.2).2.2
    · rw [Set.disjoint_left]
      rintro e ((h1 | h1) | h1) h2
      · exact ((N.mem_sinkPartEdges_iff F₂ U₂ e).mp h1.2).2.2
          ((N.mem_revCutEdges_iff F₂ U₂ e).mp h2.2).2.2
      · exact ((N.mem_cutEdges_iff F₂ U₂ e).mp h1.2).2.2
          ((N.mem_revCutEdges_iff F₂ U₂ e).mp h2.2).2.2
      · exact ((N.mem_revCutEdges_iff F₂ U₂ e).mp h2.2).2.1
          ((N.mem_sourcePartEdges_iff F₂ U₂ e).mp h1.2).2.1
  have hC₂_cost : edgeSetCost w₁ C₂ =
      edgeSetCost w₁ C₂p + edgeSetCost w₁ C₁0 + edgeSetCost w₁ C₂m := by
    rw [hC₂part]
    rw [edgeSetCost_union_of_disjoint, edgeSetCost_union_of_disjoint]
    · rw [Set.disjoint_left]
      intro e h1 h2
      exact ((N.mem_sinkPartEdges_iff F₁ U₁ e).mp h1.2).2.1
        ((N.mem_cutEdges_iff F₁ U₁ e).mp h2.1).2.1
    · rw [Set.disjoint_left]
      rintro e (h1 | h1) h2
      · exact ((N.mem_sinkPartEdges_iff F₁ U₁ e).mp h1.2).2.1
          ((N.mem_sourcePartEdges_iff F₁ U₁ e).mp h2.2).2.1
      · exact ((N.mem_cutEdges_iff F₁ U₁ e).mp h1.1).2.2
          ((N.mem_sourcePartEdges_iff F₁ U₁ e).mp h2.2).2.2
  obtain ⟨K₁, hK₁, hK₁sub⟩ := N.exists_cut_subset_upper F len hpath hU₁ hU₂ hmin₁.minimal hlen
  obtain ⟨K₂, hK₂, hK₂sub⟩ := N.exists_cut_subset_lower F len hpath hU₁ hU₂ hmin₁.minimal hlen
  have hK₁av : K₁ ⊆ avail₁ := by
    refine hK₁sub.trans ?_
    rintro e ((h | h) | h)
    · exact hC₂av h.1
    · exact hmin₁.isMinCost.subset h.1
    · exact hmin₁.isMinCost.subset h.1
  have hK₂av : K₂ ⊆ avail₁ := by
    refine hK₂sub.trans ?_
    rintro e ((h | h) | h)
    · exact hC₂av h.1
    · exact hmin₁.isMinCost.subset h.1
    · exact hmin₁.isMinCost.subset h.1
  have hineq1 : edgeSetCost w₁ C₁ ≤ edgeSetCost w₁ (C₂p ∪ C₁0 ∪ C₁p) :=
    (hmin₁.isMinCost.le_cost K₁ hK₁ hK₁av).trans (edgeSetCost_mono w₁ hK₁sub)
  have hineq2 : edgeSetCost w₁ C₁ ≤ edgeSetCost w₁ (C₂m ∪ C₁0 ∪ C₁m) :=
    (hmin₁.isMinCost.le_cost K₂ hK₂ hK₂av).trans (edgeSetCost_mono w₁ hK₂sub)
  have hU1_cost : edgeSetCost w₁ (C₂p ∪ C₁0 ∪ C₁p) =
      edgeSetCost w₁ C₂p + edgeSetCost w₁ C₁0 + edgeSetCost w₁ C₁p := by
    rw [edgeSetCost_union_of_disjoint, edgeSetCost_union_of_disjoint]
    · rw [Set.disjoint_left]
      intro e h1 h2
      exact ((N.mem_sinkPartEdges_iff F₁ U₁ e).mp h1.2).2.1
        ((N.mem_cutEdges_iff F₁ U₁ e).mp h2.1).2.1
    · rw [Set.disjoint_left]
      rintro e (h1 | h1) h2
      · exact ((N.mem_sinkPartEdges_iff F₁ U₁ e).mp h1.2).2.1
          ((N.mem_cutEdges_iff F₁ U₁ e).mp h2.1).2.1
      · exact ((N.mem_sinkPartEdges_iff F₂ U₂ e).mp h2.2).2.1
          ((N.mem_cutEdges_iff F₂ U₂ e).mp h1.2).2.1
  have hU2_cost : edgeSetCost w₁ (C₂m ∪ C₁0 ∪ C₁m) =
      edgeSetCost w₁ C₂m + edgeSetCost w₁ C₁0 + edgeSetCost w₁ C₁m := by
    rw [edgeSetCost_union_of_disjoint, edgeSetCost_union_of_disjoint]
    · rw [Set.disjoint_left]
      intro e h1 h2
      exact ((N.mem_cutEdges_iff F₁ U₁ e).mp h2.1).2.2
        ((N.mem_sourcePartEdges_iff F₁ U₁ e).mp h1.2).2.2
    · rw [Set.disjoint_left]
      rintro e (h1 | h1) h2
      · exact ((N.mem_cutEdges_iff F₁ U₁ e).mp h2.1).2.2
          ((N.mem_sourcePartEdges_iff F₁ U₁ e).mp h1.2).2.2
      · exact ((N.mem_cutEdges_iff F₂ U₂ e).mp h1.2).2.2
          ((N.mem_sourcePartEdges_iff F₂ U₂ e).mp h2.2).2.2
  rw [hU1_cost] at hineq1
  rw [hU2_cost] at hineq2
  have hle_w1 : edgeSetCost w₁ C₁ ≤ edgeSetCost w₁ C₂ := by
    rw [← NNReal.coe_le_coe] at hineq1 hineq2 ⊢
    have h1 : (edgeSetCost w₁ C₁ : ℝ) =
        edgeSetCost w₁ C₁p + edgeSetCost w₁ C₁0 + edgeSetCost w₁ C₁m + edgeSetCost w₁ C₁R := by
      exact_mod_cast hC₁_cost
    have h2 : (edgeSetCost w₁ C₂ : ℝ) =
        edgeSetCost w₁ C₂p + edgeSetCost w₁ C₁0 + edgeSetCost w₁ C₂m := by
      exact_mod_cast hC₂_cost
    have hR0 : (0 : ℝ) ≤ edgeSetCost w₁ C₁R := (edgeSetCost w₁ C₁R).2
    push_cast at hineq1 hineq2
    linarith
  exact hle_w1.trans (edgeSetCost_mono_weight hw C₂)

/-- The `k`-step cut decomposition `(N_i, X_i, C_i)` (`i = 0, ..., k - 1`, corresponding to
`1, ..., k` in Equations (1)–(2), `main.tex:330-355`) of a $k$-crashing plan `X` under monotone
marginal edge costs `margCost`. -/
structure CrashingDecomposition [Fintype E] (N : AOENetwork V E)
    (margCost : E → ℕ → ℝ≥0) (k : ℕ) (X : E → ℕ) where
  /-- Edge set of `N_{i+1}`. -/
  edges : Fin k → Set E
  /-- Edge lengths of `N_{i+1}`. -/
  len : Fin k → E → ℕ
  /-- Cumulative edge crashes before step `i + 1`. -/
  usedCount : Fin k → E → ℕ
  /-- Remaining plan `X_{i+1} = X \ (C_1 ∪ ... ∪ C_i)`. -/
  remPlan : Fin k → E → ℕ
  /-- Source-side vertex partition `U_{i+1}` inducing `C_{i+1}`. -/
  part : Fin k → Set V
  /-- Critical edge set `N_{i+1}^*` of `N_{i+1}`. -/
  crit : Fin k → Set E
  /-- Cut `C_{i+1} = \mincut(N_{i+1}^*, X_{i+1})`. -/
  cut : Fin k → Set E
  /-- `N_1 = N` has full edge set. -/
  edges_zero : ∀ h : 0 < k, edges ⟨0, h⟩ = Set.univ
  /-- `usedCount 0 = 0`. -/
  usedCount_zero : ∀ h : 0 < k, usedCount ⟨0, h⟩ = 0
  /-- `edges (i + 1) = crit i`. -/
  edges_succ : ∀ (i : ℕ) (hi : i + 1 < k), edges ⟨i + 1, hi⟩ = crit ⟨i, Nat.lt_of_succ_lt hi⟩
  /-- `usedCount (i + 1) e = usedCount i e + indicatorPlan (cut i) e`. -/
  usedCount_succ : ∀ (i : ℕ) (hi : i + 1 < k) (e : E),
    usedCount ⟨i + 1, hi⟩ e =
      usedCount ⟨i, Nat.lt_of_succ_lt hi⟩ e + indicatorPlan (cut ⟨i, Nat.lt_of_succ_lt hi⟩) e
  /-- `len i e = N.normLen e - usedCount i e`. -/
  len_eq : ∀ (i : Fin k) (e : E), len i e = N.normLen e - usedCount i e
  /-- `remPlan i e = X e - usedCount i e`. -/
  remPlan_eq : ∀ (i : Fin k) (e : E), remPlan i e = X e - usedCount i e
  /-- Cumulative crashes never exceed `X`. -/
  usedCount_le : ∀ (i : Fin k) (e : E), usedCount i e + indicatorPlan (cut i) e ≤ X e
  /-- Each `N_{i+1}` has an $s$-$t$ path. -/
  hasSTPath : ∀ i : Fin k, N.HasSTPath (edges i)
  /-- `crit i = N.critEdges (edges i) (len i)`. -/
  crit_eq : ∀ i : Fin k, crit i = N.critEdges (edges i) (len i)
  /-- `part i` is an $s$-$t$ partition. -/
  part_isST : ∀ i : Fin k, N.IsSTPartition (part i)
  /-- `cut i = N.cutEdges (crit i) (part i)`. -/
  cut_eq : ∀ i : Fin k, cut i = N.cutEdges (crit i) (part i)
  /-- `C_{i+1} = \mincut(N_{i+1}^*, X_{i+1})` with respect to step marginal costs. -/
  cut_isMinCut : ∀ i : Fin k,
    N.IsMinCut (crit i) (planSupport (remPlan i)) (fun e ↦ margCost e (usedCount i e)) (cut i)
  /-- Proposition 2, part 1 (`main.tex:363`): `d(N_{i+1}) + i = d(N)`. -/
  duration_eq : ∀ i : Fin k, N.subDuration (edges i) (len i) + i.val = N.duration
  /-- Lemma 2 (`\label{lem:cost_i}`, `main.tex:418`): `\cost(C_i) ≤ \cost(C_{i+1})`. -/
  cutCost_mono : ∀ (i : ℕ) (hi : i + 1 < k),
    edgeSetCost (fun e ↦ margCost e (usedCount ⟨i, Nat.lt_of_succ_lt hi⟩ e))
      (cut ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
    edgeSetCost (fun e ↦ margCost e (usedCount ⟨i + 1, hi⟩ e))
      (cut ⟨i + 1, hi⟩)

/-- Step state used to construct `CrashingDecomposition` recursively. -/
private structure DecompState [Fintype E] (N : AOENetwork V E) (margCost : E → ℕ → ℝ≥0)
    (k : ℕ) (X : E → ℕ) (i : ℕ) where
  edges : Set E
  usedCount : E → ℕ
  part : Set V
  used_le_X : ∀ e, usedCount e ≤ X e
  hasST : N.HasSTPath edges
  dur_eq : N.subDuration edges (fun e ↦ N.normLen e - usedCount e) + i = N.duration
  part_isST : N.IsSTPartition part
  cut_min : N.IsMinCut (N.critEdges edges (fun e ↦ N.normLen e - usedCount e))
    (planSupport (fun e ↦ X e - usedCount e)) (fun e ↦ margCost e (usedCount e))
    (N.cutEdges (N.critEdges edges (fun e ↦ N.normLen e - usedCount e)) part)

/-- Existence of the full `k`-step cut decomposition for any $k$-crashing plan `X` under monotone
marginal edge costs (`main.tex:330-420`). -/
theorem exists_crashingDecomposition [Finite V] [Fintype E] (N : AOENetwork V E)
    (margCost : E → ℕ → ℝ≥0) (hm : ∀ e, Monotone (margCost e))
    {k : ℕ} {X : E → ℕ} (hX : N.IsCrashingPlan k X) :
    Nonempty (N.CrashingDecomposition margCost k X) := by
  have hstep : ∀ (i : ℕ), i < k →
      (s : DecompState N margCost k X i) → i + 1 < k →
      ∃ s' : DecompState N margCost k X (i + 1),
        s'.edges = N.critEdges s.edges (fun e ↦ N.normLen e - s.usedCount e) ∧
        (∀ e, s'.usedCount e = s.usedCount e +
          indicatorPlan (N.cutEdges (N.critEdges s.edges
            (fun e ↦ N.normLen e - s.usedCount e)) s.part) e) := by
    intro i _ s hi1
    set len := fun e ↦ N.normLen e - s.usedCount e
    set F' := N.critEdges s.edges len
    set C := N.cutEdges F' s.part
    set used' := fun e ↦ s.usedCount e + indicatorPlan C e
    have hused'_le : ∀ e, used' e ≤ X e := by
      intro e
      by_cases he : e ∈ C
      · have hpos : 0 < X e - s.usedCount e :=
          (mem_planSupport_iff (fun e' ↦ X e' - s.usedCount e') e).mp
            (s.cut_min.isMinCost.subset he)
        rw [show used' e = s.usedCount e + 1 by simp [used', he]]
        omega
      · rw [show used' e = s.usedCount e by simp [used', he]]
        exact s.used_le_X e
    have hlen_pos : ∀ e ∈ C, 1 ≤ len e := by
      intro e he
      have hpos : 0 < X e - s.usedCount e :=
        (mem_planSupport_iff (fun e' ↦ X e' - s.usedCount e') e).mp
          (s.cut_min.isMinCost.subset he)
      have hval := hX.isValid.le e
      have hmle := N.minLen_le_normLen e
      have hule := s.used_le_X e
      dsimp only [len]
      omega
    have hlen'_eq : (fun e ↦ N.normLen e - used' e) = (fun e ↦ len e - indicatorPlan C e) := by
      funext e
      dsimp only [used', len]
      omega
    have hdur' : N.subDuration F' (fun e ↦ N.normLen e - used' e) + (i + 1) = N.duration := by
      rw [hlen'_eq]
      have hdrop : N.subDuration F' (fun e ↦ len e - indicatorPlan C e) + 1 =
          N.subDuration s.edges len :=
        N.subDuration_critEdges_step s.edges len s.hasST
          (N.isCut_cutEdges F' s.part_isST) s.cut_min.minimal hlen_pos
      have hd : N.subDuration s.edges len + i = N.duration := s.dur_eq
      omega
    have hexCut := N.exists_cut_next_step hi1 hX hused'_le F' hdur'
    obtain ⟨C', hC'min⟩ :=
      N.exists_isMinCut (N.critEdges F' (fun e ↦ N.normLen e - used' e))
        (planSupport (fun e ↦ X e - used' e)) (fun e ↦ margCost e (used' e)) hexCut
    have hC'cut := hC'min.isMinCost.isCut
    rw [isCut_iff] at hC'cut
    obtain ⟨U', hU', hC'eq⟩ := hC'cut
    subst hC'eq
    exact ⟨⟨F', used', U', hused'_le, N.hasSTPath_critEdges s.edges len s.hasST,
      hdur', hU', hC'min⟩, rfl, fun _ ↦ rfl⟩
  have hchain : ∀ m (hm_le : m ≤ k),
      ∃ states : ∀ i : Fin m, DecompState N margCost k X i.val,
        (∀ h0 : 0 < m, (states ⟨0, h0⟩).edges = Set.univ ∧ (states ⟨0, h0⟩).usedCount = 0) ∧
        (∀ (i : ℕ) (hi : i + 1 < m),
          (states ⟨i + 1, hi⟩).edges =
            N.critEdges (states ⟨i, Nat.lt_of_succ_lt hi⟩).edges
              (fun e ↦ N.normLen e - (states ⟨i, Nat.lt_of_succ_lt hi⟩).usedCount e) ∧
          ∀ e, (states ⟨i + 1, hi⟩).usedCount e =
            (states ⟨i, Nat.lt_of_succ_lt hi⟩).usedCount e +
              indicatorPlan (N.cutEdges
                (N.critEdges (states ⟨i, Nat.lt_of_succ_lt hi⟩).edges
                  (fun e ↦ N.normLen e - (states ⟨i, Nat.lt_of_succ_lt hi⟩).usedCount e))
                (states ⟨i, Nat.lt_of_succ_lt hi⟩).part) e) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i ↦ Fin.elim0 i, fun h ↦ absurd h (Nat.lt_irrefl 0),
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm_le
      cases m with
      | zero =>
        have h0k : 0 < k := hm_le
        have hdur0 : N.subDuration Set.univ (fun e ↦ N.normLen e - (0 : E → ℕ) e) + 0 =
            N.duration := by
          rw [duration_eq_subDuration, Nat.add_zero]
          rfl
        have hex0 := N.exists_cut_next_step h0k hX (fun _ ↦ Nat.zero_le _) Set.univ hdur0
        obtain ⟨C₀, hC₀min⟩ :=
          N.exists_isMinCut (N.critEdges Set.univ (fun e ↦ N.normLen e - (0 : E → ℕ) e))
            (planSupport (fun e ↦ X e - (0 : E → ℕ) e))
            (fun e ↦ margCost e ((0 : E → ℕ) e)) hex0
        have hC₀cut := hC₀min.isMinCost.isCut
        rw [isCut_iff] at hC₀cut
        obtain ⟨U₀, hU₀, hC₀eq⟩ := hC₀cut
        subst hC₀eq
        let s0 : DecompState N margCost k X 0 :=
          ⟨Set.univ, 0, U₀, fun _ ↦ Nat.zero_le _, N.hasSTPath_univ, hdur0, hU₀, hC₀min⟩
        let f0 : ∀ i : Fin 1, DecompState N margCost k X i.val :=
          fun i ↦ Eq.ndrec s0 (show (0 : ℕ) = i.val by omega)
        refine ⟨f0, fun _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ by omega⟩
      | succ m' =>
        obtain ⟨prev, hprev0, hprevSucc⟩ := ih (Nat.le_of_succ_le hm_le)
        have hmk : m' < k := by omega
        have hm1k : m' + 1 < k := hm_le
        obtain ⟨sNext, hsEdges, hsUsed⟩ :=
          hstep m' hmk (prev ⟨m', Nat.lt_succ_self m'⟩) hm1k
        let states : ∀ i : Fin (m' + 2), DecompState N margCost k X i.val := fun i ↦
          if hlt : i.val < m' + 1 then
            prev ⟨i.val, hlt⟩
          else
            Eq.ndrec sNext (show m' + 1 = i.val by omega)
        refine ⟨states, ?_, ?_⟩
        · intro _
          have hlt0 : (0 : ℕ) < m' + 1 := Nat.succ_pos m'
          simp only [states, hlt0, ↓reduceDIte]
          exact hprev0 hlt0
        · intro i hi
          by_cases him : i < m'
          · have hlt1 : i + 1 < m' + 1 := Nat.succ_lt_succ him
            have hlt0 : i < m' + 1 := Nat.lt_of_succ_lt hlt1
            simp only [states, hlt1, hlt0, ↓reduceDIte]
            exact hprevSucc i hlt1
          · have him_eq : i = m' := by omega
            subst him_eq
            have hlt0 : i < i + 1 := Nat.lt_succ_self i
            have hnotlt : ¬ (i + 1 < i + 1) := Nat.lt_irrefl _
            dsimp only [states]
            simp only [hnotlt, hlt0, ↓reduceDIte]
            exact ⟨hsEdges, hsUsed⟩
  obtain ⟨states, hst0, hstSucc⟩ := hchain k le_rfl
  refine ⟨{
    edges := fun i ↦ (states i).edges
    len := fun i e ↦ N.normLen e - (states i).usedCount e
    usedCount := fun i ↦ (states i).usedCount
    remPlan := fun i e ↦ X e - (states i).usedCount e
    part := fun i ↦ (states i).part
    crit := fun i ↦ N.critEdges (states i).edges (fun e ↦ N.normLen e - (states i).usedCount e)
    cut := fun i ↦ N.cutEdges
      (N.critEdges (states i).edges (fun e ↦ N.normLen e - (states i).usedCount e))
      (states i).part
    edges_zero := fun h ↦ (hst0 h).1
    usedCount_zero := fun h ↦ (hst0 h).2
    edges_succ := fun i hi ↦ (hstSucc i hi).1
    usedCount_succ := fun i hi e ↦ (hstSucc i hi).2 e
    len_eq := fun _ _ ↦ rfl
    remPlan_eq := fun _ _ ↦ rfl
    usedCount_le := fun i e ↦ by
      by_cases he : e ∈ N.cutEdges
          (N.critEdges (states i).edges (fun e ↦ N.normLen e - (states i).usedCount e))
          (states i).part
      · have hpos : 0 < X e - (states i).usedCount e :=
          (mem_planSupport_iff (fun e' ↦ X e' - (states i).usedCount e') e).mp
            ((states i).cut_min.isMinCost.subset he)
        rw [indicatorPlan_apply_of_mem he]
        omega
      · rw [indicatorPlan_apply_of_notMem he, Nat.add_zero]
        exact (states i).used_le_X e
    hasSTPath := fun i ↦ (states i).hasST
    crit_eq := fun _ ↦ rfl
    part_isST := fun i ↦ (states i).part_isST
    cut_eq := fun _ ↦ rfl
    cut_isMinCut := fun i ↦ (states i).cut_min
    duration_eq := fun i ↦ (states i).dur_eq
    cutCost_mono := fun i hi ↦ by
      set si := states ⟨i, Nat.lt_of_succ_lt hi⟩
      set si1 := states ⟨i + 1, hi⟩
      set leni := fun e ↦ N.normLen e - si.usedCount e
      set Fi' := N.critEdges si.edges leni
      set Ci := N.cutEdges Fi' si.part
      have hEdges : si1.edges = Fi' := (hstSucc i hi).1
      have hUsed : ∀ e, si1.usedCount e = si.usedCount e + indicatorPlan Ci e :=
        (hstSucc i hi).2
      have hlen1 : (fun e ↦ N.normLen e - si1.usedCount e) =
          (fun e ↦ leni e - indicatorPlan Ci e) := by
        funext e; rw [hUsed e]; dsimp only [leni]; omega
      have hw : ∀ e, margCost e (si.usedCount e) ≤ margCost e (si1.usedCount e) := fun e ↦ by
        rw [hUsed e]; exact hm e (Nat.le_add_right _ _)
      have hlen_pos : ∀ e ∈ Ci, 1 ≤ leni e := by
        intro e he
        have hpos : 0 < X e - si.usedCount e :=
          (mem_planSupport_iff (fun e' ↦ X e' - si.usedCount e') e).mp
            (si.cut_min.isMinCost.subset he)
        have hval := hX.isValid.le e
        have hmle := N.minLen_le_normLen e
        have hule := si.used_le_X e
        dsimp only [leni]
        omega
      have hC₂av : N.cutEdges (N.critEdges Fi' (fun e ↦ leni e - indicatorPlan Ci e)) si1.part ⊆
          planSupport (fun e ↦ X e - si.usedCount e) := by
        intro e he
        have he' : e ∈ N.cutEdges
            (N.critEdges si1.edges (fun e ↦ N.normLen e - si1.usedCount e)) si1.part := by
          rwa [hEdges, hlen1]
        have hpos : 0 < X e - si1.usedCount e :=
          (mem_planSupport_iff (fun e' ↦ X e' - si1.usedCount e') e).mp
            (si1.cut_min.isMinCost.subset he')
        rw [hUsed e] at hpos
        rw [mem_planSupport_iff]
        omega
      have hstep_le := N.cutCost_step_le si.edges leni si.hasST hw si.part_isST si1.part_isST
        si.cut_min hlen_pos hC₂av
      simpa only [hEdges, hlen1] using hstep_le
  }⟩

/-- Every cut `C_i` in a decomposition satisfies `C_i ⊆ N_{i+1}^*` and `C_{i+1} ∩ RC_i = ∅`
(Proposition 3, applied directly to a `CrashingDecomposition`). -/
theorem CrashingDecomposition.two_formulas [Fintype E] {N : AOENetwork V E}
    {margCost : E → ℕ → ℝ≥0} {k : ℕ} {X : E → ℕ} (hX : N.IsValidPlan X)
    (D : N.CrashingDecomposition margCost k X) (i : ℕ) (hi : i + 1 < k) :
    let i₀ : Fin k := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin k := ⟨i + 1, hi⟩
    Disjoint (D.cut i₁) (N.revCutEdges (D.crit i₀) (D.part i₀)) ∧
      D.cut i₀ ⊆ D.crit i₁ := by
  intro i₀ i₁
  have hEdges : D.edges i₁ = D.crit i₀ := D.edges_succ i hi
  have hlen1 : D.len i₁ = fun e ↦ D.len i₀ e - indicatorPlan (D.cut i₀) e := by
    funext e
    rw [D.len_eq i₁ e, D.len_eq i₀ e, D.usedCount_succ i hi e]
    dsimp only [i₀]
    omega
  have hlen_pos : ∀ e ∈ D.cut i₀, 1 ≤ D.len i₀ e := by
    intro e he
    have h1 := D.usedCount_le i₀ e
    rw [indicatorPlan_apply_of_mem he] at h1
    have h2 := hX.le e
    have h3 := N.minLen_le_normLen e
    rw [D.len_eq i₀ e]
    omega
  have hmin := D.cut_isMinCut i₀
  rw [D.cut_eq i₀, D.crit_eq i₀] at hmin
  have hcrit₁ : D.crit i₁ =
      N.critEdges (N.critEdges (D.edges i₀) (D.len i₀))
        (fun e ↦ D.len i₀ e - indicatorPlan (N.cutEdges (N.critEdges (D.edges i₀) (D.len i₀))
          (D.part i₀)) e) := by
    rw [D.crit_eq i₁, hEdges, hlen1, D.cut_eq i₀, D.crit_eq i₀]
  constructor
  · have hdisj := N.disjoint_critEdges_revCutEdges (D.edges i₀) (D.len i₀)
      (D.hasSTPath i₀) (D.part_isST i₀) hmin.minimal (by rwa [← D.crit_eq i₀, ← D.cut_eq i₀])
    rw [← hcrit₁] at hdisj
    rw [D.crit_eq i₀]
    refine hdisj.mono_left ?_
    intro e he
    rw [D.cut_eq i₁, mem_cutEdges_iff] at he
    exact he.1
  · have hsub := N.cut_subset_critEdges_step (D.edges i₀) (D.len i₀) (D.hasSTPath i₀)
      (N.isCut_cutEdges _ (D.part_isST i₀)) hmin.minimal (by rwa [← D.crit_eq i₀, ← D.cut_eq i₀])
    rw [← hcrit₁] at hsub
    rwa [D.cut_eq i₀, D.crit_eq i₀]

/-- Sum of step-costs across all `k` cuts of a `CrashingDecomposition` is bounded by the total
convex cost of `X` (`\cost(\bigcup_{i=1}^k C_i) ≤ \cost(X)`, `main.tex:429-432`). -/
theorem CrashingDecomposition.sum_cutCost_le [Fintype E] {N : AOENetwork V E}
    {margCost : E → ℕ → ℝ≥0} {k : ℕ} {X : E → ℕ}
    (D : N.CrashingDecomposition margCost k X) :
    (∑ i : Fin k, edgeSetCost (fun e ↦ margCost e (D.usedCount i e)) (D.cut i)) ≤
      ∑ e : E, ∑ m ∈ Finset.range (X e), margCost e m := by
  classical
  have hsum_eq : (∑ i : Fin k, edgeSetCost (fun e ↦ margCost e (D.usedCount i e)) (D.cut i)) =
      ∑ i : Fin k, ∑ e : E, if e ∈ D.cut i then margCost e (D.usedCount i e) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact edgeSetCost_eq_sum _ _
  rw [hsum_eq, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  have aux : ∀ (m : ℕ) (hm : m ≤ k),
      (∑ i : Fin k with i.val < m, if e ∈ D.cut i then margCost e (D.usedCount i e) else 0) =
      ∑ r ∈ Finset.range (if h : m < k then D.usedCount ⟨m, h⟩ e
        else if h0 : 0 < k then
          D.usedCount ⟨k - 1, Nat.sub_lt h0 Nat.one_pos⟩ e +
            indicatorPlan (D.cut ⟨k - 1, Nat.sub_lt h0 Nat.one_pos⟩) e
        else 0), margCost e r := by
    intro m
    induction m with
    | zero =>
      intro _
      by_cases h0 : 0 < k
      · simp [h0, D.usedCount_zero h0]
      · simp [h0]
    | succ m ih =>
      intro hm
      have hmlt : m < k := Nat.lt_of_succ_le hm
      have hsplit : (Finset.univ.filter fun i : Fin k ↦ i.val < m + 1) =
          insert ⟨m, hmlt⟩ (Finset.univ.filter fun i : Fin k ↦ i.val < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hmlt⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.val < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hm)]
      simp only [hmlt, ↓reduceDIte]
      have hrhs : (if h : m + 1 < k then D.usedCount ⟨m + 1, h⟩ e
          else if h0 : 0 < k then
            D.usedCount ⟨k - 1, Nat.sub_lt h0 Nat.one_pos⟩ e +
              indicatorPlan (D.cut ⟨k - 1, Nat.sub_lt h0 Nat.one_pos⟩) e
          else 0) = D.usedCount ⟨m, hmlt⟩ e + indicatorPlan (D.cut ⟨m, hmlt⟩) e := by
        by_cases hm1 : m + 1 < k
        · simp only [hm1, ↓reduceDIte]
          exact D.usedCount_succ m hm1 e
        · have h0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le m) hmlt
          have hmeq : m = k - 1 := by omega
          simp only [hm1, h0, ↓reduceDIte]
          subst hmeq
          rfl
      rw [hrhs]
      by_cases he : e ∈ D.cut ⟨m, hmlt⟩
      · simp only [he, ↓reduceIte]
        rw [indicatorPlan_apply_of_mem he, Finset.sum_range_succ, add_comm]
      · simp only [he, ↓reduceIte]
        rw [indicatorPlan_apply_of_notMem he, Nat.add_zero, zero_add]
  have hfull := aux k le_rfl
  have hfilter_univ : (Finset.univ.filter fun i : Fin k ↦ i.val < k) = Finset.univ := by
    ext i; simp
  rw [hfilter_univ] at hfull
  simp only [Nat.lt_irrefl, ↓reduceDIte] at hfull
  rw [hfull]
  apply Finset.sum_le_sum_of_subset
  apply Finset.range_mono
  by_cases h0 : 0 < k
  · simp only [h0, ↓reduceDIte]
    exact D.usedCount_le ⟨k - 1, Nat.sub_lt h0 Nat.one_pos⟩ e
  · simp only [h0, ↓reduceDIte]
    exact Nat.zero_le _

/-- Monotonicity of cut costs across all indices `0 ≤ i ≤ j < k` in a `CrashingDecomposition`. -/
theorem CrashingDecomposition.cutCost_le_of_le [Fintype E] {N : AOENetwork V E}
    {margCost : E → ℕ → ℝ≥0} {k : ℕ} {X : E → ℕ}
    (D : N.CrashingDecomposition margCost k X) {i j : Fin k} (hij : i ≤ j) :
    edgeSetCost (fun e ↦ margCost e (D.usedCount i e)) (D.cut i) ≤
      edgeSetCost (fun e ↦ margCost e (D.usedCount j e)) (D.cut j) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i ≤ j at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hlt : i + d < k := by omega
    exact (ih hlt (Nat.le_add_right i d)).trans (D.cutCost_mono (i + d) hj)

end AOENetwork

end Papers.arxiv_2404_10514
