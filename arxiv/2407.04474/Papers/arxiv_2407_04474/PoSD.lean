module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi
   Rathi, "Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity",
   arXiv:2407.04474, https://arxiv.org/abs/2407.04474. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2407_04474.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Price of Serial Dictatorship (Theorem 4.1) and the MWPO Protocol

This module formalizes:

* Theorem 4.1 (`thm:posd`, `main.tex:286-288`, originally due to Caragiannis and Rathi 2023):
  every welfare-optimal action sequence induces a maximum-weight matching in a complete weighted
  bipartite graph.
* The Abdulkadiroğlu–Sönmez / CR23 characterization that every Pareto-optimal perfect matching is
  induced by some action sequence under serial dictatorship.
* The `MWPO` protocol (`main.tex:585-591`), producing a maximum-weight Pareto-optimal matching
  together with an action sequence inducing it.

## Main definitions

* `Papers.arxiv_2407_04474.mwpo`: computes a maximum-weight Pareto-optimal matching `M'` and
  an action sequence `π` inducing `M'` for any rank-consistent weighted bipartite graph.

## Main results

* `Papers.arxiv_2407_04474.exists_maxWeight_isParetoEfficientPerm`: every rank-consistent
  weighted bipartite graph admits a maximum-weight Pareto-optimal perfect matching.
* `Papers.arxiv_2407_04474.exists_actionSequence_of_isParetoEfficientPerm`: every Pareto-optimal
  matching is induced by some action sequence under `serialDictatorship`.
* `Papers.arxiv_2407_04474.welfareOptimal_induces_maxWeightMatching`: Theorem 4.1 (`thm:posd`).
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-- Every rank-consistent complete weighted bipartite graph has a maximum-weight Pareto-optimal
perfect matching (obtained by minimizing the sum of ranks among maximum-weight matchings). -/
theorem exists_maxWeight_isParetoEfficientPerm {n : ℕ} (w : Fin n → Fin n → ℝ) (p : Profile n)
    (hc : RankConsistent w p) :
    ∃ M : Equiv.Perm (Fin n), IsMaxWeightMatching w M ∧ IsParetoEfficientPerm p M := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨M₀, _, hM₀max⟩ := Finset.exists_max_image Finset.univ (matchingWeight w) hne
  let maxSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun M => matchingWeight w M = matchingWeight w M₀
  have hmaxNe : maxSet.Nonempty := ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let rankSum : Equiv.Perm (Fin n) → ℕ := fun M => ∑ i : Fin n, ((p i).symm (M i)).val
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image maxSet rankSum hmaxNe
  have hMeq : matchingWeight w M = matchingWeight w M₀ := (Finset.mem_filter.mp hMmem).2
  have hMmax : IsMaxWeightMatching w M := by
    intro M'
    rw [hMeq]
    exact hM₀max M' (Finset.mem_univ _)
  refine ⟨M, hMmax, ?_⟩
  rintro ⟨ν, hweak, i₀, hstrict⟩
  have hν_ge : matchingWeight w M ≤ matchingWeight w ν :=
    Finset.sum_le_sum fun i _ => hc.weight_le_of_rank_le (hweak i)
  have hν_le : matchingWeight w ν ≤ matchingWeight w M := hMmax ν
  have hν_mem : ν ∈ maxSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hsum_lt : rankSum ν < rankSum M :=
    Finset.sum_lt_sum (fun i _ => Fin.le_def.mp (hweak i))
      ⟨i₀, Finset.mem_univ _, Fin.lt_def.mp hstrict⟩
  exact (hMmin ν hν_mem).not_gt hsum_lt

/-- Every Pareto-optimal matching on `n > 0` agents assigns at least one agent to her top-ranked
item (otherwise the top-choice pointer map contains a cycle yielding a Pareto improvement). -/
private lemma exists_topChoice_of_isParetoEfficientPerm {n : ℕ} (hn : 0 < n) (p : Profile n)
    {M : Equiv.Perm (Fin n)} (hpo : IsParetoEfficientPerm p M) :
    ∃ i : Fin n, M i = p i ⟨0, hn⟩ := by
  classical
  by_contra hno
  push Not at hno
  let f : Fin n → Fin n := fun i => M.symm (p i ⟨0, hn⟩)
  have hf_ne : ∀ i : Fin n, f i ≠ i := by
    intro i hfi
    apply hno i
    have := congrArg M hfi
    simpa [f] using this.symm
  let a : ℕ → Fin n := fun k => f^[k] ⟨0, hn⟩
  have hrep : ∃ L : ℕ, 0 < L ∧ ∃ r : ℕ, a (r + L) = a r := by
    obtain ⟨u, v, huv, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => a k.val) (by simp)
    rcases Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
    · refine ⟨v.val - u.val, by omega, u.val, ?_⟩
      have : u.val + (v.val - u.val) = v.val := by omega
      rw [this]
      exact heq.symm
    · refine ⟨u.val - v.val, by omega, v.val, ?_⟩
      have : v.val + (u.val - v.val) = u.val := by omega
      rw [this]
      exact heq
  let L := Nat.find hrep
  have hLspec : 0 < L ∧ ∃ r : ℕ, a (r + L) = a r := Nat.find_spec hrep
  have hLpos : 0 < L := hLspec.1
  obtain ⟨r, hr⟩ := hLspec.2
  have ha_succ : ∀ k : ℕ, a (k + 1) = f (a k) := fun k => Function.iterate_succ_apply' f k ⟨0, hn⟩
  have hdistinct : ∀ u v : ℕ, u < L → v < L → a (r + u) = a (r + v) → u = v := by
    intro u v hu hv heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hltL : v - u < L := by omega
      have hbad : 0 < v - u ∧ ∃ r' : ℕ, a (r' + (v - u)) = a r' := by
        refine ⟨by omega, r + u, ?_⟩
        have : r + u + (v - u) = r + v := by omega
        rw [this]
        exact heq.symm
      exact Nat.find_min hrep hltL hbad
    · have hltL : u - v < L := by omega
      have hbad : 0 < u - v ∧ ∃ r' : ℕ, a (r' + (u - v)) = a r' := by
        refine ⟨by omega, r + v, ?_⟩
        have : r + v + (u - v) = r + u := by omega
        rw [this]
        exact heq
      exact Nat.find_min hrep hltL hbad
  let C : Finset (Fin n) := (Finset.range L).image (fun u => a (r + u))
  have hf_mem : ∀ x ∈ C, f x ∈ C := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [Finset.mem_range] at hu
    rw [← ha_succ, show r + u + 1 = r + (u + 1) by omega]
    by_cases hlast : u + 1 < L
    · exact Finset.mem_image.mpr ⟨u + 1, Finset.mem_range.mpr hlast, rfl⟩
    · have heqL : u + 1 = L := by omega
      rw [heqL, hr]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hLpos, by simp⟩
  let g : Fin n → Fin n := fun x => if x ∈ C then f x else x
  have hg_inj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [g, hx, hy, ↓reduceIte] at hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      rw [Finset.mem_range] at hu hv
      have hstep : a (r + (u + 1)) = a (r + (v + 1)) := by
        have hu1 : a (r + (u + 1)) = f (a (r + u)) := by
          rw [show r + (u + 1) = r + u + 1 by omega, ha_succ]
        have hv1 : a (r + (v + 1)) = f (a (r + v)) := by
          rw [show r + (v + 1) = r + v + 1 by omega, ha_succ]
        rw [hu1, hv1, hxy]
      by_cases huL : u + 1 < L <;> by_cases hvL : v + 1 < L
      · have huv : u + 1 = v + 1 := hdistinct (u + 1) (v + 1) huL hvL hstep
        congr 1; omega
      · have hv_eq : v + 1 = L := by omega
        rw [hv_eq, hr] at hstep
        have h0 := hdistinct (u + 1) 0 huL hLpos (by simpa using hstep)
        omega
      · have hu_eq : u + 1 = L := by omega
        rw [hu_eq, hr] at hstep
        have h0 := hdistinct 0 (v + 1) hLpos hvL (by simpa using hstep)
        omega
      · have : u = v := by omega
        rw [this]
    · simp only [g, hx, hy, ↓reduceIte] at hxy
      exact (hy (hxy ▸ hf_mem x hx)).elim
    · simp only [g, hx, hy, ↓reduceIte] at hxy
      exact (hx (hxy.symm ▸ hf_mem y hy)).elim
    · simp only [g, hx, hy, ↓reduceIte] at hxy
      exact hxy
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let ν : Equiv.Perm (Fin n) := σ.trans M
  apply hpo
  refine ⟨ν, ?_, a r, ?_⟩
  · intro i
    change (p i).symm (M (g i)) ≤ (p i).symm (M i)
    by_cases hi : i ∈ C
    · simp only [g, hi, ↓reduceIte, f, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact Fin.le_def.mpr (Nat.zero_le _)
    · simp only [g, hi, ↓reduceIte, le_rfl]
  · have harC : a r ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hLpos, by simp⟩
    change (p (a r)).symm (M (g (a r))) < (p (a r)).symm (M (a r))
    simp only [g, harC, ↓reduceIte, f, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    refine Fin.lt_def.mpr ?_
    have hne0 : (p (a r)).symm (M (a r)) ≠ ⟨0, hn⟩ := fun h => by
      apply hno (a r)
      have := congrArg (p (a r)) h
      simpa using this
    exact Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))

/-- Item relabeling commutes with `serialDictatorship`. -/
private lemma serialDictatorship_trans_item {n : ℕ} (p : Profile n) (τ : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    serialDictatorship (fun i => (p i).trans τ) σ = (serialDictatorship p σ).trans τ := by
  have hstep : ∀ t : ℕ, (ht : t < n) →
      serialDictatorship (fun i => (p i).trans τ) σ (σ ⟨t, ht⟩) =
        τ (serialDictatorship p σ (σ ⟨t, ht⟩)) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      let k : Fin n := ⟨t, ht⟩
      rw [← queryItem_prefixQuery_eq_serialDictatorship (fun i => (p i).trans τ) σ k]
      apply queryItem_eq_of_rank_le
      · rw [subseqPicked_prefixQuery_eq_image, Finset.mem_image]
        rintro ⟨s, hs, heq⟩
        rw [Finset.mem_filter] at hs
        rw [ih s.val hs.2 s.isLt] at heq
        have hsk : s = k := σ.injective ((serialDictatorship p σ).injective (τ.injective heq))
        have : s.val = t := congrArg Fin.val hsk
        omega
      · intro o ho
        rw [prefixQuery_agent]
        simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        by_contra hlt
        push Not at hlt
        obtain ⟨j, hjlt, hjo⟩ := serialDictatorship_taken_before p σ hlt
        rw [Equiv.symm_apply_apply] at hjlt
        apply ho
        rw [subseqPicked_prefixQuery_eq_image, Finset.mem_image]
        refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, ?_⟩
        rw [ih (σ.symm j).val hjlt (σ.symm j).isLt]
        simp [hjo]
  exact Equiv.ext fun i => by
    have h := hstep (σ.symm i).val (σ.symm i).isLt
    simpa using h

private lemma succAbove_apply_ne_zero {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (k : Fin n) :
    e ((e.symm 0).succAbove k) ≠ 0 := by
  intro h0
  have : (e.symm 0).succAbove k = e.symm 0 := e.injective (by simpa using h0)
  exact Fin.succAbove_ne (e.symm 0) k this

/-- Restricting a permutation `e` of `Fin (n + 1)` by skipping `0` in the codomain (and its
preimage `e.symm 0` in the domain). -/
private noncomputable def restrictPerm {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun k =>
    (e ((e.symm 0).succAbove k)).pred (succAbove_apply_ne_zero e k)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsucc : e ((e.symm 0).succAbove a) = e ((e.symm 0).succAbove b) := by
      have hcongr : (f a).succ = (f b).succ := congrArg Fin.succ hab
      simpa only [f, Fin.succ_pred] using hcongr
    exact Fin.succAbove_right_injective (e.injective hsucc)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private lemma restrictPerm_succ {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (k : Fin n) :
    (restrictPerm e k).succ = e ((e.symm 0).succAbove k) := by
  unfold restrictPerm
  rw [Equiv.ofBijective_apply]
  exact Fin.succ_pred _ (succAbove_apply_ne_zero e k)

private lemma restrictPerm_symm_eq {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (x : Fin n) :
    (e.symm 0).succAbove ((restrictPerm e).symm x) = e.symm x.succ := by
  apply e.injective
  rw [← restrictPerm_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma restrictPerm_symm_lt_iff {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (x y : Fin n) :
    (restrictPerm e).symm x < (restrictPerm e).symm y ↔ e.symm x.succ < e.symm y.succ := by
  rw [← restrictPerm_symm_eq e x, ← restrictPerm_symm_eq e y]
  exact (Fin.strictMono_succAbove (e.symm 0)).lt_iff_lt.symm

private lemma restrictPerm_symm_le_iff {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (x y : Fin n) :
    (restrictPerm e).symm x ≤ (restrictPerm e).symm y ↔ e.symm x.succ ≤ e.symm y.succ := by
  rw [← restrictPerm_symm_eq e x, ← restrictPerm_symm_eq e y]
  exact (Fin.strictMono_succAbove (e.symm 0)).le_iff_le.symm

/-- Extend a permutation on `Fin n` to `Fin (n + 1)` by fixing `0`. -/
private def extendPermZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun k => (σ k).succ)
  invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro k; simp
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro k; simp

private lemma extendPermZero_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPermZero σ 0 = 0 := rfl

private lemma extendPermZero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    extendPermZero σ k.succ = (σ k).succ := rfl

/-- When `M 0 = 0` and `p 0 0 = 0`, serial dictatorship on the extended order `extendPermZero π'`
extends the reduced serial dictatorship on `Fin n`. -/
private lemma serialDictatorship_extendPermZero {n : ℕ} (p : Profile (n + 1))
    (hp0 : p 0 0 = 0) (π' : Equiv.Perm (Fin n)) :
    serialDictatorship p (extendPermZero π') =
      extendPermZero (serialDictatorship (fun k => restrictPerm (p k.succ)) π') := by
  let p' : Profile n := fun k => restrictPerm (p k.succ)
  let π : Equiv.Perm (Fin (n + 1)) := extendPermZero π'
  let M : Equiv.Perm (Fin (n + 1)) := extendPermZero (serialDictatorship p' π')
  have hstep : ∀ t : ℕ, (ht : t < n + 1) →
      serialDictatorship p π (π ⟨t, ht⟩) = M (π ⟨t, ht⟩) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      cases t with
      | zero =>
        have hk0 : (⟨0, ht⟩ : Fin (n + 1)) = 0 := rfl
        rw [hk0, ← queryItem_prefixQuery_eq_serialDictatorship p π 0, prefixQuery_zero,
          queryItem_emptyQuery]
        simp [π, M, extendPermZero_zero, hp0]
      | succ t =>
        let k : Fin n := ⟨t, by omega⟩
        have hks : (⟨t + 1, ht⟩ : Fin (n + 1)) = k.succ := rfl
        rw [hks, ← queryItem_prefixQuery_eq_serialDictatorship p π k.succ]
        have hπk : π k.succ = (π' k).succ := extendPermZero_succ π' k
        have hMk : M (π k.succ) = (serialDictatorship p' π' (π' k)).succ := by
          rw [hπk]; exact extendPermZero_succ _ _
        rw [hMk]
        apply queryItem_eq_of_rank_le
        · rw [subseqPicked_prefixQuery_eq_image, Finset.mem_image]
          rintro ⟨s, hs, heq⟩
          rw [Finset.mem_filter] at hs
          rw [ih s.val hs.2 s.isLt] at heq
          have hsk : s = k.succ := π.injective (M.injective heq)
          have : s.val = t + 1 := congrArg Fin.val hsk
          omega
        · intro o ho
          rw [prefixQuery_agent, hπk]
          rcases Fin.eq_zero_or_eq_succ o with rfl | ⟨o', rfl⟩
          · exfalso
            apply ho
            rw [subseqPicked_prefixQuery_eq_image, Finset.mem_image]
            refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            have h0 := ih 0 (by omega) (by omega)
            simpa [π, M, extendPermZero_zero] using h0
          · rw [← restrictPerm_symm_le_iff (p (π' k).succ)]
            by_contra hlt
            push Not at hlt
            obtain ⟨j', hj'lt, hj'o⟩ := serialDictatorship_taken_before p' π' hlt
            rw [Equiv.symm_apply_apply] at hj'lt
            have hlt_t : (π'.symm j').val < t := hj'lt
            apply ho
            rw [subseqPicked_prefixQuery_eq_image, Finset.mem_image]
            let s : Fin (n + 1) := (π'.symm j').succ
            have hs_lt : s.val < t + 1 := by
              change (π'.symm j').val + 1 < t + 1
              omega
            refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt⟩, ?_⟩
            rw [ih s.val hs_lt s.isLt]
            have hπs : π s = j'.succ := by
              change extendPermZero π' (π'.symm j').succ = j'.succ
              rw [extendPermZero_succ, Equiv.apply_symm_apply]
            rw [hπs]
            change extendPermZero (serialDictatorship p' π') j'.succ = o'.succ
            rw [extendPermZero_succ, hj'o]
  exact Equiv.ext fun i => by
    have h := hstep (π.symm i).val (π.symm i).isLt
    simpa using h

/-- Every Pareto-optimal perfect matching is induced by some action sequence under deterministic
serial dictatorship (Abdulkadiroğlu–Sönmez 1998; Caragiannis–Rathi 2023, Theorem 14). -/
theorem exists_actionSequence_of_isParetoEfficientPerm :
    ∀ {n : ℕ} (p : Profile n) {M : Equiv.Perm (Fin n)},
      IsParetoEfficientPerm p M → ∃ π : Equiv.Perm (Fin n), serialDictatorship p π = M
  | 0, _, _, _ => ⟨Equiv.refl _, by ext i; exact Fin.elim0 i⟩
  | n + 1, p, M, hpo => by
    obtain ⟨i₀, hi₀⟩ := exists_topChoice_of_isParetoEfficientPerm (Nat.succ_pos n) p hpo
    let j₀ := M i₀
    let τA : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let τO : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let p₁ : Profile (n + 1) := fun i => (p (τA i)).trans τO
    let M₁ : Equiv.Perm (Fin (n + 1)) := (τA.trans M).trans τO
    have hM₁0 : M₁ 0 = 0 := by
      simp [M₁, τA, τO, j₀]
    have hp₁0 : p₁ 0 0 = 0 := by
      have hi₀' : M i₀ = p i₀ 0 := hi₀
      simp [p₁, τA, τO, j₀, ← hi₀']
    have hpo₁ : IsParetoEfficientPerm p₁ M₁ := by
      rintro ⟨ν₁, hweak, a, hstrict⟩
      let ν : Equiv.Perm (Fin (n + 1)) := (τA.symm.trans ν₁).trans τO.symm
      apply hpo
      refine ⟨ν, ?_, τA a, ?_⟩
      · intro i
        have h := hweak (τA.symm i)
        simpa [p₁, M₁, ν, τA, τO] using h
      · have h := hstrict
        simpa [p₁, M₁, ν, τA, τO] using h
    let p' : Profile n := fun k => restrictPerm (p₁ k.succ)
    let M' : Equiv.Perm (Fin n) := restrictPerm M₁
    have hM'succ : ∀ k : Fin n, (M' k).succ = M₁ k.succ := by
      intro k
      have hsymm0 : M₁.symm 0 = 0 := by
        apply M₁.injective
        rw [Equiv.apply_symm_apply, hM₁0]
      have h := restrictPerm_succ M₁ k
      rw [hsymm0] at h
      simpa [M', Fin.succAbove_zero] using h
    have hpo' : IsParetoEfficientPerm p' M' := by
      rintro ⟨ν', hweak, k₀, hstrict⟩
      apply hpo₁
      refine ⟨extendPermZero ν', ?_, k₀.succ, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [extendPermZero_zero, hM₁0]
        · intro k
          rw [extendPermZero_succ, ← hM'succ k]
          exact (restrictPerm_symm_le_iff (p₁ k.succ) _ _).mp (hweak k)
      · rw [extendPermZero_succ, ← hM'succ k₀]
        exact (restrictPerm_symm_lt_iff (p₁ k₀.succ) _ _).mp hstrict
    obtain ⟨π', hπ'⟩ := exists_actionSequence_of_isParetoEfficientPerm p' hpo'
    let π₁ : Equiv.Perm (Fin (n + 1)) := extendPermZero π'
    have hsd₁ : serialDictatorship p₁ π₁ = M₁ := by
      rw [serialDictatorship_extendPermZero p₁ hp₁0 π', hπ']
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [extendPermZero_zero, hM₁0]
      · intro k
        rw [extendPermZero_succ, hM'succ]
    let π : Equiv.Perm (Fin (n + 1)) := π₁.trans τA
    refine ⟨π, ?_⟩
    have htrans := serialDictatorship_trans_item (p ∘ τA) τO π₁
    have hcomp : ∀ i : Fin (n + 1),
        serialDictatorship (p ∘ τA) π₁ i = serialDictatorship p (τA * π₁) (τA i) := by
      intro i
      have hc := serialDictatorship_comp p τA (τA * π₁) i
      simpa using hc
    have hπeq : τA * π₁ = π := by
      ext i
      simp [π, Equiv.Perm.mul_apply, Equiv.trans_apply]
    exact Equiv.ext fun i => by
      have h1 := Equiv.congr_fun hsd₁ (τA.symm i)
      have h2 : serialDictatorship p₁ π₁ (τA.symm i) =
          τO (serialDictatorship (p ∘ τA) π₁ (τA.symm i)) := by
        simpa [p₁] using Equiv.congr_fun htrans (τA.symm i)
      rw [h2, hcomp (τA.symm i), hπeq, Equiv.apply_symm_apply] at h1
      have hM1i : M₁ (τA.symm i) = τO (M i) := by
        simp [M₁]
      rw [hM1i] at h1
      exact τO.injective h1

/-- The `MWPO(G')` protocol (`main.tex:585-591`): given edge weights `w` and a rank-consistent
strict profile `p`, returns a pair `(M', π)` where `M'` is a maximum-weight Pareto-optimal
matching and `π` is an action sequence inducing `M'` under `serialDictatorship`. -/
noncomputable def mwpo {n : ℕ} (w : Fin n → Fin n → ℝ) (p : Profile n) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) := by
  classical
  exact if hc : RankConsistent w p then
    let hM := exists_maxWeight_isParetoEfficientPerm w p hc
    let M' := Classical.choose hM
    let hpo := (Classical.choose_spec hM).2
    let π := Classical.choose (exists_actionSequence_of_isParetoEfficientPerm p hpo)
    (M', π)
  else
    (Equiv.refl _, Equiv.refl _)

lemma mwpo_isMaxWeightMatching {n : ℕ} {w : Fin n → Fin n → ℝ} {p : Profile n}
    (hc : RankConsistent w p) : IsMaxWeightMatching w (mwpo w p).1 := by
  simp only [mwpo, hc, ↓reduceDIte]
  exact (Classical.choose_spec (exists_maxWeight_isParetoEfficientPerm w p hc)).1

lemma mwpo_isParetoEfficientPerm {n : ℕ} {w : Fin n → Fin n → ℝ} {p : Profile n}
    (hc : RankConsistent w p) : IsParetoEfficientPerm p (mwpo w p).1 := by
  simp only [mwpo, hc, ↓reduceDIte]
  exact (Classical.choose_spec (exists_maxWeight_isParetoEfficientPerm w p hc)).2

lemma mwpo_serialDictatorship {n : ℕ} {w : Fin n → Fin n → ℝ} {p : Profile n}
    (hc : RankConsistent w p) : serialDictatorship p (mwpo w p).2 = (mwpo w p).1 := by
  simp only [mwpo, hc, ↓reduceDIte]
  exact Classical.choose_spec
    (exists_actionSequence_of_isParetoEfficientPerm p
      (Classical.choose_spec (exists_maxWeight_isParetoEfficientPerm w p hc)).2)

/-- **Theorem 4.1** (`thm:posd`, `main.tex:286-288`): Any welfare-optimal action sequence induces
a maximum-weight matching in a complete weighted bipartite graph. -/
theorem welfareOptimal_induces_maxWeightMatching {n : ℕ} (G : OSMInstance n)
    {π : Equiv.Perm (Fin n)} (hopt : IsWelfareOptimal G π) :
    IsMaxWeightMatching G.weight (serialDictatorship G.profile π) := by
  intro M
  let pair := mwpo G.weight G.profile
  have hmax : IsMaxWeightMatching G.weight pair.1 := mwpo_isMaxWeightMatching G.rank_consistent
  have hsd : serialDictatorship G.profile pair.2 = pair.1 :=
    mwpo_serialDictatorship G.rank_consistent
  calc
    matchingWeight G.weight M ≤ matchingWeight G.weight pair.1 := hmax M
    _ = socialWelfare G pair.2 := (socialWelfare_eq_matchingWeight_of_sd hsd).symm
    _ ≤ socialWelfare G π := hopt pair.2
    _ = matchingWeight G.weight (serialDictatorship G.profile π) :=
      socialWelfare_eq_matchingWeight_of_sd rfl

/-- Existence of a welfare-optimal action sequence (witnessed by `mwpo`). -/
theorem exists_welfareOptimal_actionSequence {n : ℕ} (G : OSMInstance n) :
    ∃ π : Equiv.Perm (Fin n), IsWelfareOptimal G π := by
  refine ⟨(mwpo G.weight G.profile).2, isWelfareOptimal_of_isMaxWeightMatching_sd ?_⟩
  rw [mwpo_serialDictatorship G.rank_consistent]
  exact mwpo_isMaxWeightMatching G.rank_consistent

end Papers.arxiv_2407_04474
