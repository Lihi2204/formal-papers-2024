module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.Defs
public import Papers.arxiv_2409_01963.MMSAndEFX
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Simultaneous `2/3`-MMS and EF1 Complete Allocations

This module formalizes Section 6 (`sec:main-2`, `main.tex:712-772`) of Hannaneh Akrami and
Nidhi Rathi, *Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`).

We build Algorithm 3 (`alg:envy-cycle`, `envyCycleElimination`) directly on top of the canonical
`CslibFrontier` envy-cycle elimination routine
`Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.eliminateCycles`, proving agent-wise
monotonicity and `α`-`EF1` preservation for arbitrary `α ∈ [0, 1]`, and compose it with Algorithm 2
(`approxMMSandEFX`) to obtain Algorithm 4 (`alg:approx-mms+ef1`, `approxMMSandEF1`).

## Main definitions

* `Papers.arxiv_2409_01963.envyCycleElimination`: Algorithm 3 (`alg:envy-cycle`,
  `main.tex:721-741`), extending any partial allocation `X` to a complete allocation by alternating
  `CslibFrontier`'s `eliminateCycles` with assigning an unallocated good to an unenvied source.
* `Papers.arxiv_2409_01963.approxMMSandEF1`: Algorithm 4 (`alg:approx-mms+ef1`,
  `main.tex:754-763`), running `approxMMSandEFX` followed by `envyCycleElimination`.

## Main results

* `Papers.arxiv_2409_01963.envyCycleElimination_approxEF1_spec`,
  `Papers.arxiv_2409_01963.envyCycleElimination_spec`: Lemma `lem:envy-cycle`
  (`main.tex:746-752`, Lipton et al. 2004) — given a partial `α`-`EF1` (in particular `EF1`)
  allocation `X`, `envyCycleElimination` returns a complete `α`-`EF1` (resp. `EF1`) allocation `Y`
  satisfying `v_i(Y_i) ≥ v_i(X_i)` for every agent `i`.
* `Papers.arxiv_2409_01963.approxMMSandEF1_spec`: Theorem `thm:ef1+MMS` (`main.tex:767-772`)
  — Algorithm 4 returns a complete allocation that is both `EF1` and `2/3`-`MMS`.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section EnvyCycleMonotonicity

private theorem envies_of_envyCyclePerm {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (hn : 0 < n) (A : BundleAllocation n m)
    (hno : ¬ (Finset.univ.filter fun s => V.IsUnenvied A s).Nonempty) (x : Fin n) :
    V.val x (A.bundle x) ≤ V.val x (A.bundle (V.envyCyclePerm hn A hno x)) := by
  have hEnv (j : Fin n) : (Finset.univ.filter fun i => V.envies A i j).Nonempty := by
    by_contra hemp
    exact hno ⟨j, Finset.mem_filter.2
      ⟨Finset.mem_univ j, fun i hi => hemp ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩⟩⟩
  let pred (j : Fin n) : Fin n := (Finset.univ.filter fun i => V.envies A i j).min' (hEnv j)
  have hpred_env (j : Fin n) : V.envies A (pred j) j :=
    (Finset.mem_filter.1 ((Finset.univ.filter fun i => V.envies A i j).min'_mem (hEnv j))).2
  let j₀ : Fin n := pred^[n] ⟨0, hn⟩
  let O : Finset (Fin n) := (Finset.range n).image fun k => pred^[k] j₀
  set σ := V.envyCyclePerm hn A hno
  have hτ_apply (y : Fin n) : σ.symm y = if y ∈ O then pred y else y := rfl
  have hτy : (if σ x ∈ O then pred (σ x) else σ x) = x := by
    simpa only [hτ_apply] using σ.symm_apply_apply x
  by_cases hyO : σ x ∈ O
  · rw [ite_eq_left hyO] at hτy
    have henv := hpred_env (σ x)
    rw [hτy] at henv
    exact le_of_lt henv
  · rw [ite_eq_right hyO] at hτy
    rw [hτy]

private theorem IsApproxEF1.relabel_of_le {n m : ℕ} {W : AdditiveValuation n m ℝ} {α : ℝ}
    {A : BundleAllocation n m} (hEF1 : IsApproxEF1 W α A) {σ : Equiv.Perm (Fin n)}
    (himp : ∀ i : Fin n, W.bundleVal i (A.bundle i) ≤ W.bundleVal i (A.bundle (σ i))) :
    IsApproxEF1 W α (A.relabel σ) := by
  rw [isApproxEF1_iff] at hEF1 ⊢
  intro i j
  simp only [BundleAllocation.relabel_bundle]
  exact (hEF1 i (σ j)).imp (fun h => h.trans (himp i))
    (fun ⟨g, hg, h⟩ => ⟨g, hg, h.trans (himp i)⟩)

private theorem IsApproxEF1.giveGood_of_isUnenvied {n m : ℕ} {W : AdditiveValuation n m ℝ}
    {α : ℝ} (hα : α ≤ 1) {A : BundleAllocation n m} (hEF1 : IsApproxEF1 W α A)
    {s : Fin n} (hUn : W.toMonotoneValuation.IsUnenvied A s) {g : Fin m}
    (hg : g ∉ A.allocatedGoods) :
    IsApproxEF1 W α (A.giveGood s g hg) := by
  rw [isApproxEF1_iff] at hEF1 ⊢
  intro i j
  have hmono_i : W.bundleVal i (A.bundle i) ≤ W.bundleVal i ((A.giveGood s g hg).bundle i) := by
    rcases eq_or_ne i s with rfl | his
    · rw [BundleAllocation.giveGood_bundle_self]
      exact bundleVal_mono W i (Finset.subset_insert _ _)
    · rw [BundleAllocation.giveGood_bundle_of_ne A g hg his]
  rcases eq_or_ne j s with rfl | hjs
  · right
    rw [BundleAllocation.giveGood_bundle_self]
    have hg_not : g ∉ A.bundle j := fun hmem =>
      hg (BundleAllocation.mem_allocatedGoods.2 ⟨j, hmem⟩)
    refine ⟨g, Finset.mem_insert_self g _, ?_⟩
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hg_not]
    have hun : W.bundleVal i (A.bundle j) ≤ W.bundleVal i (A.bundle i) := not_lt.1 (hUn i)
    have hmul : α * W.bundleVal i (A.bundle j) ≤ W.bundleVal i (A.bundle j) := by
      have h0 : 0 ≤ W.bundleVal i (A.bundle j) := W.bundleVal_nonneg i _
      nlinarith
    exact (hmul.trans hun).trans hmono_i
  · rw [BundleAllocation.giveGood_bundle_of_ne A g hg hjs]
    exact (hEF1 i j).imp (fun h => h.trans hmono_i)
      (fun ⟨g', hg', h⟩ => ⟨g', hg', h.trans hmono_i⟩)

private theorem eliminateCyclesAux_mono_and_approxEF1 {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (hn : 0 < n) {α : ℝ} :
    ∀ (fuel : ℕ) (A : BundleAllocation n m),
      W.toMonotoneValuation.envyEdgeCount A ≤ fuel →
      IsApproxEF1 W α A →
      let res := W.toMonotoneValuation.eliminateCyclesAux hn fuel A
      W.toMonotoneValuation.IsUnenvied res.alloc res.source ∧
        IsApproxEF1 W α res.alloc ∧
        res.alloc.allocatedGoods = A.allocatedGoods ∧
        (∀ i : Fin n, W.bundleVal i (A.bundle i) ≤ W.bundleVal i (res.alloc.bundle i))
  | 0, A, hfuel, hEF1 => by
    dsimp only [MonotoneValuation.eliminateCyclesAux]
    split_ifs with h
    · exact ⟨(Finset.mem_filter.1
        ((Finset.univ.filter fun s => W.toMonotoneValuation.IsUnenvied A s).min'_mem h)).2,
        hEF1, rfl, fun _ => le_rfl⟩
    · exfalso
      have hEnv (j : Fin n) : (Finset.univ.filter fun i =>
          W.toMonotoneValuation.envies A i j).Nonempty := by
        by_contra hemp
        exact h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, fun i hi =>
          hemp ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩⟩⟩
      let pred (j : Fin n) : Fin n :=
        (Finset.univ.filter fun i => W.toMonotoneValuation.envies A i j).min' (hEnv j)
      have hpred_env (j : Fin n) : W.toMonotoneValuation.envies A (pred j) j :=
        (Finset.mem_filter.1 ((Finset.univ.filter fun i =>
          W.toMonotoneValuation.envies A i j).min'_mem (hEnv j))).2
      have hpos : 0 < W.toMonotoneValuation.envyEdgeCount A := by
        have hmem : (⟨0, hn⟩ : Fin n) ∈ W.toMonotoneValuation.envyTargets A (pred ⟨0, hn⟩) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpred_env ⟨0, hn⟩⟩
        have hc : 0 < (W.toMonotoneValuation.envyTargets A (pred ⟨0, hn⟩)).card :=
          Finset.card_pos.2 ⟨⟨0, hn⟩, hmem⟩
        have hle : (W.toMonotoneValuation.envyTargets A (pred ⟨0, hn⟩)).card ≤
            W.toMonotoneValuation.envyEdgeCount A := by
          unfold MonotoneValuation.envyEdgeCount
          exact Finset.single_le_sum (f := fun i => (W.toMonotoneValuation.envyTargets A i).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (pred ⟨0, hn⟩))
        omega
      omega
  | k + 1, A, hfuel, hEF1 => by
    dsimp only [MonotoneValuation.eliminateCyclesAux]
    split_ifs with h
    · exact ⟨(Finset.mem_filter.1
        ((Finset.univ.filter fun s => W.toMonotoneValuation.IsUnenvied A s).min'_mem h)).2,
        hEF1, rfl, fun _ => le_rfl⟩
    · let σ := W.toMonotoneValuation.envyCyclePerm hn A h
      have himp_strict :
          (∀ x : Fin n, σ x = x ∨ W.toMonotoneValuation.envies A x (σ x)) ∧
            ∃ x₀ : Fin n, σ x₀ ≠ x₀ := by
        have hEnv (j : Fin n) : (Finset.univ.filter fun i =>
            W.toMonotoneValuation.envies A i j).Nonempty := by
          by_contra hemp
          exact h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, fun i hi =>
            hemp ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩⟩⟩
        let pred (j : Fin n) : Fin n :=
          (Finset.univ.filter fun i => W.toMonotoneValuation.envies A i j).min' (hEnv j)
        have hpred_env (j : Fin n) : W.toMonotoneValuation.envies A (pred j) j :=
          (Finset.mem_filter.1 ((Finset.univ.filter fun i =>
            W.toMonotoneValuation.envies A i j).min'_mem (hEnv j))).2
        let j₀ : Fin n := pred^[n] ⟨0, hn⟩
        let O : Finset (Fin n) := (Finset.range n).image fun k => pred^[k] j₀
        have hτ_apply (y : Fin n) : σ.symm y = if y ∈ O then pred y else y := rfl
        refine ⟨fun x => ?_, j₀, fun hEq => ?_⟩
        · have hτy : (if σ x ∈ O then pred (σ x) else σ x) = x := by
            simpa only [hτ_apply] using σ.symm_apply_apply x
          by_cases hyO : σ x ∈ O
          · rw [ite_eq_left hyO] at hτy
            have henv := hpred_env (σ x)
            exact Or.inr (by rwa [hτy] at henv)
          · exact Or.inl (by rwa [ite_eq_right hyO] at hτy)
        · have hj₀O : j₀ ∈ O := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩
          have hτj₀ : σ.symm j₀ = j₀ := calc
            σ.symm j₀ = σ.symm (σ j₀) := by rw [hEq]
            _ = j₀ := σ.symm_apply_apply j₀
          rw [hτ_apply, ite_eq_left hj₀O] at hτj₀
          exact lt_irrefl _ (hτj₀ ▸ hpred_env j₀)
      have hlt := W.toMonotoneValuation.envyEdgeCount_relabel_lt himp_strict.1 himp_strict.2
      have hstep_le : ∀ i : Fin n, W.bundleVal i (A.bundle i) ≤ W.bundleVal i (A.bundle (σ i)) :=
        fun i => envies_of_envyCyclePerm W.toMonotoneValuation hn A h i
      have hEF1' : IsApproxEF1 W α (A.relabel σ) := hEF1.relabel_of_le hstep_le
      obtain ⟨hUn, hEF1_res, halloc, hmono⟩ :=
        eliminateCyclesAux_mono_and_approxEF1 W hn k (A.relabel σ) (by omega) hEF1'
      refine ⟨hUn, hEF1_res, halloc.trans (BundleAllocation.allocatedGoods_relabel A σ),
        fun i => ?_⟩
      exact (hstep_le i).trans (hmono i)

/-- Agent-wise monotonicity and `α`-`EF1` preservation of `CslibFrontier`'s `eliminateCycles`. -/
theorem eliminateCycles_mono_and_approxEF1 {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    {α : ℝ} {A : BundleAllocation n m} (hEF1 : IsApproxEF1 W α A) :
    let res := W.toMonotoneValuation.eliminateCycles hn A
    W.toMonotoneValuation.IsUnenvied res.alloc res.source ∧
      IsApproxEF1 W α res.alloc ∧
      res.alloc.allocatedGoods = A.allocatedGoods ∧
      (∀ i : Fin n, W.bundleVal i (A.bundle i) ≤ W.bundleVal i (res.alloc.bundle i)) :=
  eliminateCyclesAux_mono_and_approxEF1 W hn (W.toMonotoneValuation.envyEdgeCount A) A le_rfl hEF1

end EnvyCycleMonotonicity

section AlgorithmThreeAndFour

/-- Fuel-indexed loop for **Algorithm 3 (`alg:envy-cycle`, `main.tex:721-741`)**, allocating one
remaining good from `pool A` at each step after calling `CslibFrontier`'s `eliminateCycles`. -/
private noncomputable def envyCycleEliminationAux {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (hn : 0 < n) : ℕ → BundleAllocation n m → BundleAllocation n m
  | 0, A => A
  | fuel + 1, A =>
    if h : (pool A).Nonempty then
      let cyc := W.toMonotoneValuation.eliminateCycles hn A
      let g := (pool A).min' h
      if hg : g ∉ cyc.alloc.allocatedGoods then
        envyCycleEliminationAux W hn fuel (cyc.alloc.giveGood cyc.source g hg)
      else
        cyc.alloc
    else
      A

private theorem envyCycleEliminationAux_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    {α : ℝ} (hα : α ≤ 1) :
    ∀ (fuel : ℕ) (A : BundleAllocation n m),
      (pool A).card ≤ fuel →
      IsApproxEF1 W α A →
      let Y := envyCycleEliminationAux W hn fuel A
      Y.IsComplete ∧
        IsApproxEF1 W α Y ∧
        (∀ i : Fin n, W.bundleVal i (A.bundle i) ≤ W.bundleVal i (Y.bundle i))
  | 0, A, hfuel, hEF1 => by
    dsimp only [envyCycleEliminationAux]
    have hemp : pool A = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hfuel)
    exact ⟨pool_eq_empty_iff_isComplete.1 hemp, hEF1, fun _ => le_rfl⟩
  | fuel + 1, A, hfuel, hEF1 => by
    dsimp only [envyCycleEliminationAux]
    by_cases h : (pool A).Nonempty
    · rw [dite_eq_left h]
      set cyc := W.toMonotoneValuation.eliminateCycles hn A
      obtain ⟨hUn, hEF1_cyc, halloc_cyc, hmono_cyc⟩ :=
        eliminateCycles_mono_and_approxEF1 W hn hEF1
      let g := (pool A).min' h
      have hg_pool : g ∈ pool A := Finset.min'_mem (pool A) h
      have hg : g ∉ cyc.alloc.allocatedGoods := by
        rw [halloc_cyc]
        exact (Finset.mem_sdiff.1 hg_pool).2
      rw [dite_eq_left hg]
      let A' := cyc.alloc.giveGood cyc.source g hg
      have hpool_eq : pool A' = (pool A).erase g := by
        rw [pool_giveGood cyc.alloc cyc.source g hg]
        ext x
        simp only [Finset.mem_erase, mem_pool_iff_not_mem_allocatedGoods, cyc, halloc_cyc]
      have hcard' : (pool A').card ≤ fuel := by
        rw [hpool_eq, Finset.card_erase_of_mem hg_pool]
        have hpos : 0 < (pool A).card := Finset.card_pos.2 h
        omega
      have hEF1' : IsApproxEF1 W α A' := hEF1_cyc.giveGood_of_isUnenvied hα hUn hg
      obtain ⟨hcomp, hEF1_fin, hmono_fin⟩ :=
        envyCycleEliminationAux_spec W hn hα fuel A' hcard' hEF1'
      refine ⟨hcomp, hEF1_fin, fun i => ?_⟩
      have hmono_give : W.bundleVal i (cyc.alloc.bundle i) ≤ W.bundleVal i (A'.bundle i) := by
        by_cases his : i = cyc.source
        · subst his
          rw [BundleAllocation.giveGood_bundle_self]
          exact bundleVal_mono W cyc.source (Finset.subset_insert _ _)
        · rw [BundleAllocation.giveGood_bundle_of_ne cyc.alloc g hg his]
      exact ((hmono_cyc i).trans hmono_give).trans (hmono_fin i)
    · rw [dite_eq_right h]
      have hemp : pool A = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
      exact ⟨pool_eq_empty_iff_isComplete.1 hemp, hEF1, fun _ => le_rfl⟩

/-- **Algorithm 3 (`alg:envy-cycle`, `main.tex:721-741`)**: extends any partial allocation `X` to
a complete allocation using `CslibFrontier`'s envy-cycle elimination (`eliminateCycles`). -/
noncomputable def envyCycleElimination {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (X : BundleAllocation n m) : BundleAllocation n m :=
  envyCycleEliminationAux W hn (pool X).card X

/-- Generalized **Lemma `lem:envy-cycle` (`main.tex:746-752`)** for `α`-`EF1` (`α ≤ 1`): given a
partial `α`-`EF1` allocation `X`, `envyCycleElimination` returns a complete `α`-`EF1` allocation
`Y` satisfying `v_i(Y_i) ≥ v_i(X_i)` for every agent `i`. -/
theorem envyCycleElimination_approxEF1_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    {α : ℝ} (hα : α ≤ 1) {X : BundleAllocation n m} (hX : IsApproxEF1 W α X) :
    let Y := envyCycleElimination W hn X
    Y.IsComplete ∧
      IsApproxEF1 W α Y ∧
      (∀ i : Fin n, W.bundleVal i (X.bundle i) ≤ W.bundleVal i (Y.bundle i)) :=
  envyCycleEliminationAux_spec W hn hα (pool X).card X le_rfl hX

/-- **Lemma `lem:envy-cycle` (`main.tex:746-752`, Lipton et al. 2004)**: given a partial `EF1`
allocation `X`, `envyCycleElimination` returns a complete `EF1` allocation `Y` such that
`v_i(Y_i) ≥ v_i(X_i)` for all `i ∈ [n]`. -/
theorem envyCycleElimination_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    {X : BundleAllocation n m} (hX : IsEF1 W X) :
    let Y := envyCycleElimination W hn X
    Y.IsComplete ∧
      IsEF1 W Y ∧
      (∀ i : Fin n, W.bundleVal i (X.bundle i) ≤ W.bundleVal i (Y.bundle i)) := by
  have hspec := envyCycleElimination_approxEF1_spec W hn (α := 1) le_rfl
    ((isApproxEF1_one_iff W X).2 hX)
  exact ⟨hspec.1, (isApproxEF1_one_iff W _).1 hspec.2.1, hspec.2.2⟩

/-- **Algorithm 4 (`alg:approx-mms+ef1`, `main.tex:754-763`)**: computes a complete allocation
that is both `EF1` and `2/3`-`MMS` by running `approxMMSandEFX` followed by
`envyCycleElimination`. -/
noncomputable def approxMMSandEF1 {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  envyCycleElimination W hn (approxMMSandEFX W hn)

/-- **Theorem `thm:ef1+MMS` (`main.tex:767-772`)**: For any fair division instance with additive
valuations, Algorithm 4 (`approxMMSandEF1`) returns a complete allocation that is both `EF1` and
`2/3`-`MMS`. -/
theorem approxMMSandEF1_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    let Y := approxMMSandEF1 W hn
    Y.IsComplete ∧ IsEF1 W Y ∧ IsApproxMMS W hn (2 / 3) Y := by
  obtain ⟨hEFX, hMMS⟩ := approxMMSandEFX_spec W hn
  obtain ⟨hcomp, hEF1, hge⟩ := envyCycleElimination_spec W hn hEFX.isEF1
  refine ⟨hcomp, hEF1, ?_⟩
  rw [isApproxMMS_iff] at hMMS ⊢
  intro i
  exact (hMMS i).trans (hge i)

end AlgorithmThreeAndFour

end Papers.arxiv_2409_01963
