module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.Basic
public import Papers.arxiv_2401_12604.Pseudoexpectation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Pseudodistribution and Pigeon-Alphabet Decision-Tree Bound

This module formalizes Section 4 of *On Pigeonhole Principles and Ramsey in TFNP*
(arXiv:2401.12604): the matching pseudodistribution (`def:matching-pseudodistribution`), the
main query-reduction lower bound separating `(t+1)-Pigeon` from `t-Pigeon` (`thm:lb`), the
strictness of the Pigeon Hierarchy `PiH^{dt}` (`cor:pih-sep`), the general parameter lower
bound (`thm:general_lb`), and the exact characterization of equality in the Pecking Order
(`thm:posep`).

## Main definitions

* `PigeonAssign`: partial pigeon-to-hole assignments `Fin M → Option (Fin N)` with domain,
  degree, consistency, merge, extension, and partial injectivity.
* `matchingEval`: the degree-`D` matching pseudodistribution (`def:matching-pseudodistribution`)
  assigning `1 / N.descFactorial (deg σ)` to partial injections `σ` and `0` otherwise.
* `pigeonLeavesAux`, `pigeonLeaves`: pigeon-aligned leaf decomposition of any binary decision tree
  querying `Fin (M * bitWidth N)`.

## Main results

* `sum_matchingEval_le_of_tInconsistent`: pigeon-alphabet version of Lemma
  `lem:decision-tree-bound` (`main.tex:1058`) for the matching pseudodistribution.
* `no_holePigeonReduction_pigeon_of_lt`: Theorem `thm:lb` and generalized Theorem `thm:general_lb`
  (`main.tex:1131`, `main.tex:1159`).
* `not_polyLogRed_tightPigeon_succ`, `tPPPdt_ssubset_succ`: Corollary `cor:pih-sep`
  (`main.tex:1155`, strictness of the Pigeon Hierarchy `t-PPP^{dt} ⊊ (t+1)-PPP^{dt}`).
* `tPPPdt_eq_iff_polynomiallyClose`: Theorem `thm:posep` (`main.tex:1167`, `a-PPP^{dt} = b-PPP^{dt}`
  if and only if `a` and `b` are polynomially close, for monotone polynomially bounded `a, b ≥ 2`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-! ### Partial pigeon assignments and the matching pseudodistribution -/

/-- A partial pigeon-to-hole assignment for `M` pigeons and `N` holes. -/
abbrev PigeonAssign (M N : ℕ) : Type := Fin M → Option (Fin N)

namespace PigeonAssign

variable {M N : ℕ}

/-- The empty partial pigeon assignment. -/
@[expose] def empty : PigeonAssign M N := fun _ => none

/-- The set of pigeons assigned a hole by `σ`. -/
@[expose] def dom (σ : PigeonAssign M N) : Finset (Fin M) :=
  Finset.univ.filter fun p => (σ p).isSome

theorem dom_eq_filter (σ : PigeonAssign M N) :
    σ.dom = Finset.univ.filter fun p => (σ p).isSome := rfl

/-- Number of pigeons assigned by `σ`. -/
@[expose] def deg (σ : PigeonAssign M N) : ℕ := (dom σ).card

theorem deg_eq_card_dom (σ : PigeonAssign M N) : σ.deg = σ.dom.card := rfl

/-- A total map `h : Fin M → Fin N` satisfies `σ` if it agrees with every assigned pigeon. -/
@[expose] def Satisfies (σ : PigeonAssign M N) (h : Fin M → Fin N) : Prop :=
  ∀ p v, σ p = some v → h p = v

/-- Two partial assignments are consistent if they agree on all commonly assigned pigeons. -/
@[expose] def Consistent (σ₁ σ₂ : PigeonAssign M N) : Prop :=
  ∀ p v₁ v₂, σ₁ p = some v₁ → σ₂ p = some v₂ → v₁ = v₂

theorem consistent_refl (σ : PigeonAssign M N) : σ.Consistent σ :=
  fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)

theorem consistent_symm {σ₁ σ₂ : PigeonAssign M N} (h : σ₁.Consistent σ₂) : σ₂.Consistent σ₁ :=
  fun p v₁ v₂ h1 h2 => (h p v₂ v₁ h2 h1).symm

/-- Merge two partial assignments, preferring `σ₁` where both are defined (symmetric when
consistent). -/
@[expose] def merge (σ₁ σ₂ : PigeonAssign M N) : PigeonAssign M N :=
  fun p => (σ₁ p).or (σ₂ p)

/-- Extend `σ` by assigning pigeon `p` to hole `v`. -/
@[expose] def extend (σ : PigeonAssign M N) (p : Fin M) (v : Fin N) : PigeonAssign M N :=
  Function.update σ p (some v)

theorem extend_apply (σ : PigeonAssign M N) (p : Fin M) (v : Fin N) (q : Fin M) :
    σ.extend p v q = Function.update σ p (some v) q := rfl

theorem extend_self (σ : PigeonAssign M N) (p : Fin M) (v : Fin N) :
    σ.extend p v p = some v := by
  simp [extend]

theorem extend_of_ne (σ : PigeonAssign M N) {p q : Fin M} (v : Fin N) (h : q ≠ p) :
    σ.extend p v q = σ q := by
  simp [extend, h]

/-- `σ` is a partial matching (injective on its domain). -/
@[expose] def IsPartialInj (σ : PigeonAssign M N) : Prop :=
  ∀ p₁ p₂ v, σ p₁ = some v → σ p₂ = some v → p₁ = p₂

theorem mem_dom_iff (σ : PigeonAssign M N) (p : Fin M) :
    p ∈ σ.dom ↔ ∃ v, σ p = some v := by
  simp [dom, Option.isSome_iff_exists]

theorem dom_empty : (empty : PigeonAssign M N).dom = ∅ := by
  ext p; simp [dom, empty]

theorem deg_empty : (empty : PigeonAssign M N).deg = 0 := by
  simp [deg, dom_empty]

theorem isPartialInj_empty : (empty : PigeonAssign M N).IsPartialInj :=
  fun _ _ _ h => nomatch h

theorem dom_extend (σ : PigeonAssign M N) (p : Fin M) (v : Fin N) :
    (σ.extend p v).dom = insert p σ.dom := by
  ext q
  simp only [mem_dom_iff, Finset.mem_insert, extend]
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

theorem deg_extend (σ : PigeonAssign M N) (p : Fin M) (v : Fin N) (hp : σ p = none) :
    (σ.extend p v).deg = σ.deg + 1 := by
  have hnot : p ∉ σ.dom := by simp [mem_dom_iff, hp]
  simp [deg, dom_extend, Finset.card_insert_of_notMem hnot]

theorem dom_merge (σ₁ σ₂ : PigeonAssign M N) :
    (σ₁.merge σ₂).dom = σ₁.dom ∪ σ₂.dom := by
  ext p
  simp only [mem_dom_iff, Finset.mem_union, merge]
  cases σ₁ p <;> cases σ₂ p <;> simp

theorem merge_eq_some_iff {σ₁ σ₂ : PigeonAssign M N} (hc : σ₁.Consistent σ₂) (p : Fin M)
    (v : Fin N) :
    σ₁.merge σ₂ p = some v ↔ σ₁ p = some v ∨ σ₂ p = some v := by
  unfold merge
  cases h1 : σ₁ p with
  | none => simp
  | some v₁ =>
    cases h2 : σ₂ p with
    | none => simp
    | some v₂ =>
      have heq := hc p v₁ v₂ h1 h2
      subst heq
      simp

theorem merge_empty_left (σ : PigeonAssign M N) : (empty : PigeonAssign M N).merge σ = σ := by
  funext p; simp [merge, empty]

theorem consistent_empty_left (σ : PigeonAssign M N) :
    (empty : PigeonAssign M N).Consistent σ :=
  fun _ _ _ h => nomatch h

theorem consistent_extend_iff (σ₁ σ₂ : PigeonAssign M N) (p : Fin M) (v : Fin N)
    (hp : σ₁ p = none) :
    (σ₁.extend p v).Consistent σ₂ ↔ σ₁.Consistent σ₂ ∧ ∀ v₂, σ₂ p = some v₂ → v = v₂ := by
  constructor
  · intro h
    refine ⟨fun q v₁ v₂ h1 h2 => ?_, fun v₂ h2 => h p v v₂ (by simp [extend]) h2⟩
    have hqp : q ≠ p := fun hEq => by subst hEq; simp [hp] at h1
    exact h q v₁ v₂ (by simp [extend, Function.update_of_ne hqp, h1]) h2
  · rintro ⟨hc, hv⟩ q v₁ v₂ h1 h2
    by_cases hqp : q = p
    · subst hqp
      simp only [extend, Function.update_self, Option.some.injEq] at h1
      subst h1
      exact hv v₂ h2
    · simp only [extend, Function.update_of_ne hqp] at h1
      exact hc q v₁ v₂ h1 h2

theorem extend_merge_eq {σ₁ σ₂ : PigeonAssign M N} (p : Fin M) (v : Fin N)
    (hp1 : σ₁ p = none) (hp2 : σ₂ p = none) :
    (σ₁.extend p v).merge σ₂ = (σ₁.merge σ₂).extend p v := by
  funext q
  by_cases hqp : q = p
  · subst hqp; simp [merge, extend]
  · simp [merge, extend, Function.update_of_ne hqp]

theorem merge_extend_of_some {σ₁ σ₂ : PigeonAssign M N} (p : Fin M) (v : Fin N)
    (hp1 : σ₁ p = none) (hp2 : σ₂ p = some v) :
    (σ₁.extend p v).merge σ₂ = σ₁.merge σ₂ := by
  funext q
  by_cases hqp : q = p
  · subst hqp; simp [merge, extend, hp1, hp2]
  · simp [merge, extend, Function.update_of_ne hqp]

theorem isPartialInj_extend_iff (σ : PigeonAssign M N) (p : Fin M) (v : Fin N)
    (hp : σ p = none) :
    (σ.extend p v).IsPartialInj ↔ σ.IsPartialInj ∧ ∀ q, σ q ≠ some v := by
  constructor
  · intro hinj
    refine ⟨fun q₁ q₂ w h1 h2 => ?_, fun q hq => ?_⟩
    · have hq1 : q₁ ≠ p := fun h => by subst h; simp [hp] at h1
      have hq2 : q₂ ≠ p := fun h => by subst h; simp [hp] at h2
      exact hinj q₁ q₂ w (by simp [extend, hq1, h1]) (by simp [extend, hq2, h2])
    · have hqp : q ≠ p := fun h => by subst h; simp [hp] at hq
      exact hqp (hinj q p v (by simp [extend, hqp, hq]) (by simp [extend]))
  · rintro ⟨hinj, hfresh⟩ q₁ q₂ w h1 h2
    by_cases hq1 : q₁ = p <;> by_cases hq2 : q₂ = p
    · rw [hq1, hq2]
    · subst hq1
      simp only [extend, Function.update_self, Option.some.injEq] at h1
      subst h1
      simp only [extend, Function.update_of_ne hq2] at h2
      exact False.elim (hfresh q₂ h2)
    · subst hq2
      simp only [extend, Function.update_self, Option.some.injEq] at h2
      subst h2
      simp only [extend, Function.update_of_ne hq1] at h1
      exact False.elim (hfresh q₁ h1)
    · simp only [extend, Function.update_of_ne hq1] at h1
      simp only [extend, Function.update_of_ne hq2] at h2
      exact hinj q₁ q₂ w h1 h2

/-- Merge a finite family of pairwise-consistent partial pigeon assignments indexed by `idx`. -/
noncomputable def mergeFamily {ι : Type*} (idx : Finset ι) (f : ι → PigeonAssign M N) :
    PigeonAssign M N :=
  by
    classical
    exact fun p =>
      if h : ∃ i ∈ idx, (f i p).isSome then
        f (Classical.choose h) p
      else
        none

theorem mergeFamily_eq_some_iff {ι : Type*} (idx : Finset ι) (f : ι → PigeonAssign M N)
    (hcons : ∀ i ∈ idx, ∀ j ∈ idx, (f i).Consistent (f j)) (p : Fin M) (v : Fin N) :
    mergeFamily idx f p = some v ↔ ∃ i ∈ idx, f i p = some v := by
  classical
  unfold mergeFamily
  split_ifs with h
  · constructor
    · intro hv
      exact ⟨Classical.choose h, (Classical.choose_spec h).1, hv⟩
    · rintro ⟨i, hi, hiv⟩
      have hspec := Classical.choose_spec h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hspec.2
      have heq := hcons (Classical.choose h) hspec.1 i hi p w v hw hiv
      rw [hw, heq]
  · simp only [false_iff, not_exists, not_and]
    intro i hi hiv
    exact h ⟨i, hi, by simp [hiv]⟩

theorem dom_mergeFamily {ι : Type*} (idx : Finset ι) (f : ι → PigeonAssign M N)
    (hcons : ∀ i ∈ idx, ∀ j ∈ idx, (f i).Consistent (f j)) :
    (mergeFamily idx f).dom = idx.biUnion fun i => (f i).dom := by
  ext p
  simp only [mem_dom_iff, Finset.mem_biUnion, mergeFamily_eq_some_iff idx f hcons]
  exact ⟨fun ⟨v, i, hi, hv⟩ => ⟨i, hi, v, hv⟩, fun ⟨i, hi, v, hv⟩ => ⟨v, i, hi, hv⟩⟩

theorem deg_mergeFamily_le {ι : Type*} (idx : Finset ι) (f : ι → PigeonAssign M N)
    (hcons : ∀ i ∈ idx, ∀ j ∈ idx, (f i).Consistent (f j)) :
    (mergeFamily idx f).deg ≤ ∑ i ∈ idx, (f i).deg := by
  rw [deg, dom_mergeFamily idx f hcons]
  exact Finset.card_biUnion_le

theorem satisfies_mergeFamily_iff {ι : Type*} (idx : Finset ι) (f : ι → PigeonAssign M N)
    (hcons : ∀ i ∈ idx, ∀ j ∈ idx, (f i).Consistent (f j)) (h : Fin M → Fin N) :
    (mergeFamily idx f).Satisfies h ↔ ∀ i ∈ idx, (f i).Satisfies h := by
  constructor
  · intro hsat i hi p v hpv
    exact hsat p v ((mergeFamily_eq_some_iff idx f hcons p v).mpr ⟨i, hi, hpv⟩)
  · intro hall p v hpv
    obtain ⟨i, hi, hiv⟩ := (mergeFamily_eq_some_iff idx f hcons p v).mp hpv
    exact hall i hi p v hiv

end PigeonAssign

/-- **Definition `def:matching-pseudodistribution`** (`main.tex:1050`): on partial pigeon
assignments `σ` of degree `≤ N`, assign `1 / N.descFactorial (deg σ)` if `σ` is a partial
injection, and `0` otherwise. -/
noncomputable def matchingEval (M N : ℕ) (σ : PigeonAssign M N) : ℝ :=
  by
    classical
    exact if σ.IsPartialInj then (1 : ℝ) / (N.descFactorial σ.deg : ℝ) else 0

theorem matchingEval_nonneg (M N : ℕ) (σ : PigeonAssign M N) :
    0 ≤ matchingEval M N σ := by
  classical
  unfold matchingEval
  split_ifs
  · positivity
  · exact le_rfl

theorem matchingEval_empty (M N : ℕ) :
    matchingEval M N PigeonAssign.empty = 1 := by
  classical
  simp [matchingEval, PigeonAssign.isPartialInj_empty, PigeonAssign.deg_empty]

theorem matchingEval_eq_zero_of_not_isPartialInj (M N : ℕ) {σ : PigeonAssign M N}
    (h : ¬ σ.IsPartialInj) :
    matchingEval M N σ = 0 := by
  classical
  simp [matchingEval, h]

/-- Exact branching identity for the matching pseudodistribution: summing `matchingEval` over all
extensions `σ.extend p v` (`v : Fin N`) of an unassigned pigeon `p` recovers `matchingEval σ`
whenever `σ.deg + 1 ≤ N`. -/
theorem sum_matchingEval_extend (M N : ℕ) (σ : PigeonAssign M N) (p : Fin M)
    (hp : σ p = none) (hdeg : σ.deg + 1 ≤ N) :
    ∑ v : Fin N, matchingEval M N (σ.extend p v) = matchingEval M N σ := by
  classical
  by_cases hinj : σ.IsPartialInj
  · let used : Finset (Fin N) := Finset.univ.filter fun v => ∃ q, σ q = some v
    have hused_card : used.card = σ.deg := by
      have hbij : σ.dom.card = used.card := by
        refine Finset.card_bij (fun q hq => Option.get (σ q) (Finset.mem_filter.mp hq).2)
          ?_ ?_ ?_
        · intro q hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, ?_⟩
          exact (Option.some_get (Finset.mem_filter.mp hq).2).symm
        · intro q₁ hq₁ q₂ hq₂ heq
          have hs1 : σ q₁ = some (Option.get (σ q₁) (Finset.mem_filter.mp hq₁).2) :=
            (Option.some_get _).symm
          have hs2 : σ q₂ = some (Option.get (σ q₂) (Finset.mem_filter.mp hq₂).2) :=
            (Option.some_get _).symm
          rw [heq] at hs1
          exact hinj q₁ q₂ _ hs1 hs2
        · intro v hv
          obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hv).2
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hq]⟩, ?_⟩
          simp [hq]
      exact hbij.symm
    have hfresh_card : (Finset.univ.filter fun v : Fin N => v ∉ used).card = N - σ.deg := by
      have hcompl : (Finset.univ.filter fun v : Fin N => v ∉ used) = Finset.univ \ used := by
        ext v; simp
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
        Fintype.card_fin, hused_card]
    have hterm : ∀ v : Fin N,
        matchingEval M N (σ.extend p v) =
          if v ∉ used then (1 : ℝ) / (N.descFactorial (σ.deg + 1) : ℝ) else 0 := by
      intro v
      unfold matchingEval
      rw [σ.deg_extend p v hp, σ.isPartialInj_extend_iff p v hp]
      have hiff : (σ.IsPartialInj ∧ ∀ q, σ q ≠ some v) ↔ v ∉ used := by
        simp [used, hinj]
      simp only [hiff]
    rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.sum_filter, Finset.sum_const,
      hfresh_card, nsmul_eq_mul]
    unfold matchingEval
    simp only [hinj, ↓reduceIte, Nat.descFactorial_succ, Nat.cast_mul]
    have hpos_sub : (0 : ℝ) < ((N - σ.deg : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - σ.deg by omega)
    have hpos_df : (0 : ℝ) < (N.descFactorial σ.deg : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    field_simp [hpos_sub.ne', hpos_df.ne']
  · have hzero : ∀ v : Fin N, matchingEval M N (σ.extend p v) = 0 := by
      intro v
      apply matchingEval_eq_zero_of_not_isPartialInj
      rw [σ.isPartialInj_extend_iff p v hp]
      exact fun h => hinj h.1
    simp [hzero, matchingEval_eq_zero_of_not_isPartialInj M N hinj]

/-- Evaluate the matching pseudoexpectation on the product of `W` and `σ` (`0` if inconsistent). -/
noncomputable def matchingProd (M N : ℕ) (W σ : PigeonAssign M N) : ℝ :=
  by
    classical
    exact if W.Consistent σ then matchingEval M N (W.merge σ) else 0

theorem sum_matchingProd_extend (M N : ℕ) (W σ : PigeonAssign M N) (p : Fin M)
    (hpW : W p = none) (hdeg : (W.merge σ).deg + 1 ≤ N ∨ (σ p).isSome) :
    ∑ v : Fin N, matchingProd M N (W.extend p v) σ = matchingProd M N W σ := by
  classical
  by_cases hc : W.Consistent σ
  · cases hsp : σ p with
    | none =>
      have hdeg' : (W.merge σ).deg + 1 ≤ N := by
        rcases hdeg with h | h
        · exact h
        · simp [hsp] at h
      have hterm : ∀ v : Fin N,
          matchingProd M N (W.extend p v) σ = matchingEval M N ((W.merge σ).extend p v) := by
        intro v
        have hcv : (W.extend p v).Consistent σ :=
          (W.consistent_extend_iff σ p v hpW).mpr ⟨hc, fun _ h => by simp [hsp] at h⟩
        unfold matchingProd
        simp only [hcv, ↓reduceIte]
        rw [PigeonAssign.extend_merge_eq p v hpW hsp]
      rw [Finset.sum_congr rfl fun v _ => hterm v]
      have hmp : W.merge σ p = none := by simp [PigeonAssign.merge, hpW, hsp]
      rw [sum_matchingEval_extend M N (W.merge σ) p hmp hdeg']
      simp [matchingProd, hc]
    | some v₀ =>
      have hterm : ∀ v : Fin N,
          matchingProd M N (W.extend p v) σ =
            if v = v₀ then matchingEval M N (W.merge σ) else 0 := by
        intro v
        unfold matchingProd
        by_cases hv : v = v₀
        · subst hv
          have hcv : (W.extend p v).Consistent σ :=
            (W.consistent_extend_iff σ p v hpW).mpr
              ⟨hc, fun v₂ h2 => by rw [hsp] at h2; exact Option.some.inj h2⟩
          simp only [hcv, ↓reduceIte]
          rw [PigeonAssign.merge_extend_of_some p v hpW hsp]
        · have hncv : ¬ (W.extend p v).Consistent σ := fun h =>
            hv (((W.consistent_extend_iff σ p v hpW).mp h).2 v₀ hsp)
          simp only [hncv, hv, ↓reduceIte]
      rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_ite_eq' Finset.univ v₀]
      simp [matchingProd, hc]
  · have hzero : ∀ v : Fin N, matchingProd M N (W.extend p v) σ = 0 := by
      intro v
      unfold matchingProd
      rw [W.consistent_extend_iff σ p v hpW]
      simp [hc]
    rw [Finset.sum_congr rfl fun v _ => hzero v, Finset.sum_const_zero]
    simp [matchingProd, hc]

/-! ### Pigeon-aligned decision-tree leaves on `Fin (M * bitWidth N)` -/

/-- Expand a binary decision tree on `Fin (M * bitWidth N)` into pigeon-aligned leaves `(σ, out)`,
where every queried pigeon has its entire hole in `Fin N` determined by `σ`. -/
def pigeonLeavesAux {M N : ℕ} {β : Type*} :
    PigeonAssign M N → DecisionTree (Fin (M * bitWidth N)) β →
      List (PigeonAssign M N × β)
  | σ, .leaf b => [(σ, b)]
  | σ, .node idx t₀ t₁ =>
    let q := finProdFinEquiv.symm idx
    match σ q.1 with
    | some v =>
      if encodeFin v q.2 then pigeonLeavesAux σ t₁ else pigeonLeavesAux σ t₀
    | none =>
      (List.finRange N).flatMap fun v =>
        if encodeFin v q.2 then
          pigeonLeavesAux (σ.extend q.1 v) t₁
        else
          pigeonLeavesAux (σ.extend q.1 v) t₀

/-- Root-to-leaf pigeon-aligned decomposition of a binary decision tree on `pigeonRel`. -/
@[expose] def pigeonLeaves {M N : ℕ} {β : Type*} (T : DecisionTree (Fin (M * bitWidth N)) β) :
    List (PigeonAssign M N × β) :=
  pigeonLeavesAux PigeonAssign.empty T

theorem pigeonLeavesAux_deg_le {M N : ℕ} {β : Type*}
    (σ : PigeonAssign M N) (T : DecisionTree (Fin (M * bitWidth N)) β) :
    ∀ pair ∈ pigeonLeavesAux σ T, pair.1.deg ≤ σ.deg + T.depth := by
  induction T generalizing σ with
  | leaf b =>
    intro pair hp
    simp only [pigeonLeavesAux, List.mem_singleton] at hp
    subst hp; simp
  | node idx t₀ t₁ ih₀ ih₁ =>
    intro pair hp
    unfold pigeonLeavesAux at hp
    set q := finProdFinEquiv.symm idx
    cases hq : σ q.1 with
    | some v =>
      simp only [hq] at hp
      split_ifs at hp
      · exact (ih₁ σ pair hp).trans (by simp [DecisionTree.depth_node]; omega)
      · exact (ih₀ σ pair hp).trans (by simp [DecisionTree.depth_node]; omega)
    | none =>
      simp only [hq] at hp
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp
      split_ifs at hv
      · have h := ih₁ (σ.extend q.1 v) pair hv
        rw [σ.deg_extend q.1 v hq] at h
        exact h.trans (by simp [DecisionTree.depth_node]; omega)
      · have h := ih₀ (σ.extend q.1 v) pair hv
        rw [σ.deg_extend q.1 v hq] at h
        exact h.trans (by simp [DecisionTree.depth_node]; omega)

theorem pigeonLeaves_deg_le {M N : ℕ} {β : Type*}
    (T : DecisionTree (Fin (M * bitWidth N)) β) :
    ∀ pair ∈ pigeonLeaves T, pair.1.deg ≤ T.depth := by
  intro pair hp
  have h := pigeonLeavesAux_deg_le PigeonAssign.empty T pair hp
  simpa [PigeonAssign.deg_empty] using h

theorem pigeonLeavesAux_sub {M N : ℕ} {β : Type*}
    (σ : PigeonAssign M N) (T : DecisionTree (Fin (M * bitWidth N)) β) :
    ∀ pair ∈ pigeonLeavesAux σ T, ∀ p v, σ p = some v → pair.1 p = some v := by
  induction T generalizing σ with
  | leaf b =>
    intro pair hp p v h
    simp only [pigeonLeavesAux, List.mem_singleton] at hp
    subst hp; exact h
  | node idx t₀ t₁ ih₀ ih₁ =>
    intro pair hp p v h
    unfold pigeonLeavesAux at hp
    set q := finProdFinEquiv.symm idx
    cases hq : σ q.1 with
    | some w =>
      simp only [hq] at hp
      split_ifs at hp
      · exact ih₁ σ pair hp p v h
      · exact ih₀ σ pair hp p v h
    | none =>
      simp only [hq] at hp
      obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hp
      have hpq : p ≠ q.1 := fun heq => by subst heq; simp [hq] at h
      have hext : (σ.extend q.1 w) p = some v := by
        simp [PigeonAssign.extend, Function.update_of_ne hpq, h]
      split_ifs at hw
      · exact ih₁ _ pair hw p v hext
      · exact ih₀ _ pair hw p v hext

theorem pigeonLeavesAux_eval {M N : ℕ} {β : Type*}
    (σ : PigeonAssign M N) (T : DecisionTree (Fin (M * bitWidth N)) β) :
    ∀ pair ∈ pigeonLeavesAux σ T, ∀ h : Fin M → Fin N,
      pair.1.Satisfies h → T.eval (encodeMap h) = pair.2 := by
  induction T generalizing σ with
  | leaf b =>
    intro pair hp h _
    simp only [pigeonLeavesAux, List.mem_singleton] at hp
    subst hp; rfl
  | node idx t₀ t₁ ih₀ ih₁ =>
    intro pair hp h hsat
    unfold pigeonLeavesAux at hp
    set q := finProdFinEquiv.symm idx
    cases hq : σ q.1 with
    | some v =>
      simp only [hq] at hp
      have hpq : pair.1 q.1 = some v := by
        split_ifs at hp
        · exact pigeonLeavesAux_sub σ t₁ pair hp q.1 v hq
        · exact pigeonLeavesAux_sub σ t₀ pair hp q.1 v hq
      have hhq : h q.1 = v := hsat q.1 v hpq
      simp only [DecisionTree.eval_node, encodeMap_apply]
      cases hbit : encodeFin v q.2
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hp
        have heq : encodeFin (h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
            false := by
          change encodeFin (h q.1) q.2 = false; rw [hhq, hbit]
        rw [heq, Bool.cond_false]
        exact ih₀ σ pair hp h hsat
      · simp only [hbit, ↓reduceIte] at hp
        have heq : encodeFin (h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
            true := by
          change encodeFin (h q.1) q.2 = true; rw [hhq, hbit]
        rw [heq, Bool.cond_true]
        exact ih₁ σ pair hp h hsat
    | none =>
      simp only [hq] at hp
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp
      have hpq : pair.1 q.1 = some v := by
        split_ifs at hv
        · exact pigeonLeavesAux_sub (σ.extend q.1 v) t₁ pair hv q.1 v
            (by simp [PigeonAssign.extend])
        · exact pigeonLeavesAux_sub (σ.extend q.1 v) t₀ pair hv q.1 v
            (by simp [PigeonAssign.extend])
      have hhq : h q.1 = v := hsat q.1 v hpq
      simp only [DecisionTree.eval_node, encodeMap_apply]
      cases hbit : encodeFin v q.2
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hv
        have heq : encodeFin (h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
            false := by
          change encodeFin (h q.1) q.2 = false; rw [hhq, hbit]
        rw [heq, Bool.cond_false]
        exact ih₀ _ pair hv h hsat
      · simp only [hbit, ↓reduceIte] at hv
        have heq : encodeFin (h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
            true := by
          change encodeFin (h q.1) q.2 = true; rw [hhq, hbit]
        rw [heq, Bool.cond_true]
        exact ih₁ _ pair hv h hsat

theorem pigeonLeavesAux_pairwise_inconsistent {M N : ℕ} {β : Type*}
    (σ : PigeonAssign M N) (T : DecisionTree (Fin (M * bitWidth N)) β) :
    (pigeonLeavesAux σ T).Pairwise (fun a b => ¬ a.1.Consistent b.1) := by
  induction T generalizing σ with
  | leaf b => simp [pigeonLeavesAux]
  | node idx t₀ t₁ ih₀ ih₁ =>
    unfold pigeonLeavesAux
    set q := finProdFinEquiv.symm idx
    cases hq : σ q.1 with
    | some v =>
      simp only [hq]
      split_ifs
      · exact ih₁ σ
      · exact ih₀ σ
    | none =>
      simp only [hq]
      rw [List.pairwise_flatMap]
      refine ⟨fun v _ => ?_, ?_⟩
      · split_ifs
        · exact ih₁ (σ.extend q.1 v)
        · exact ih₀ (σ.extend q.1 v)
      · have hnd := List.nodup_finRange N
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab x hx y hy hc
        have hne : (List.finRange N)[a] ≠ (List.finRange N)[b] := hnd a b ha hb hab
        have hxq : x.1 q.1 = some (List.finRange N)[a] := by
          split_ifs at hx
          · exact pigeonLeavesAux_sub _ t₁ x hx q.1 _ (by simp [PigeonAssign.extend])
          · exact pigeonLeavesAux_sub _ t₀ x hx q.1 _ (by simp [PigeonAssign.extend])
        have hyq : y.1 q.1 = some (List.finRange N)[b] := by
          split_ifs at hy
          · exact pigeonLeavesAux_sub _ t₁ y hy q.1 _ (by simp [PigeonAssign.extend])
          · exact pigeonLeavesAux_sub _ t₀ y hy q.1 _ (by simp [PigeonAssign.extend])
        exact hne (hc q.1 _ _ hxq hyq)

theorem sum_pigeonLeavesAux_matchingEval {M N : ℕ} {β : Type*}
    (σ : PigeonAssign M N) (T : DecisionTree (Fin (M * bitWidth N)) β)
    (hdeg : σ.deg + T.depth ≤ N) :
    ((pigeonLeavesAux σ T).map fun pair => matchingEval M N pair.1).sum =
      matchingEval M N σ := by
  induction T generalizing σ with
  | leaf b => simp [pigeonLeavesAux]
  | node idx t₀ t₁ ih₀ ih₁ =>
    unfold pigeonLeavesAux
    set q := finProdFinEquiv.symm idx
    cases hq : σ q.1 with
    | some v =>
      simp only [hq]
      split_ifs
      · exact ih₁ σ (by simp [DecisionTree.depth_node] at hdeg; omega)
      · exact ih₀ σ (by simp [DecisionTree.depth_node] at hdeg; omega)
    | none =>
      simp only [hq]
      have hflat : ∀ (vs : List (Fin N)),
          ((vs.flatMap fun v =>
            if encodeFin v q.2 then pigeonLeavesAux (σ.extend q.1 v) t₁
            else pigeonLeavesAux (σ.extend q.1 v) t₀).map
              fun pair => matchingEval M N pair.1).sum =
          (vs.map fun v => matchingEval M N (σ.extend q.1 v)).sum := by
        intro vs
        induction vs with
        | nil => simp
        | cons v vs ihvs =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ihvs]
          congr 1
          split_ifs
          · exact ih₁ (σ.extend q.1 v) (by
              rw [σ.deg_extend q.1 v hq]; simp [DecisionTree.depth_node] at hdeg; omega)
          · exact ih₀ (σ.extend q.1 v) (by
              rw [σ.deg_extend q.1 v hq]; simp [DecisionTree.depth_node] at hdeg; omega)
      rw [hflat (List.finRange N)]
      have hfin_sum : ((List.finRange N).map fun v => matchingEval M N (σ.extend q.1 v)).sum =
          ∑ v : Fin N, matchingEval M N (σ.extend q.1 v) := by
        rw [← Fin.sum_univ_def]
      rw [hfin_sum]
      exact sum_matchingEval_extend M N σ q.1 hq (by simp [DecisionTree.depth_node] at hdeg; omega)

theorem sum_pigeonLeaves_matchingEval {M N : ℕ} {β : Type*}
    (T : DecisionTree (Fin (M * bitWidth N)) β) (hdeg : T.depth ≤ N) :
    ((pigeonLeaves T).map fun pair => matchingEval M N pair.1).sum = 1 := by
  unfold pigeonLeaves
  rw [sum_pigeonLeavesAux_matchingEval PigeonAssign.empty T
    (by simpa [PigeonAssign.deg_empty] using hdeg), matchingEval_empty]

/-! ### Pigeon-alphabet version of Lemma `lem:decision-tree-bound` (`main.tex:1058`) -/

private theorem round_budget_pigeon (t d k : ℕ) (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) + (t - 1) * k + k - 1 ≤ (t - 1) * d ^ 2 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
  have h1 : (1 + k') * (1 + k' + 1) ≤ d * (d + 1) :=
    Nat.mul_le_mul hkd (Nat.add_le_add_right hkd 1)
  have h2d : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have h2k : 2 * ((1 + k') * (1 + k' + 1) / 2) = (1 + k') * (1 + k' + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (1 + k')).two_dvd
  have hsq : d * (d + 1) ≤ 2 * d ^ 2 := by
    have hd1 : 1 ≤ d := by omega
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd1
    nlinarith
  have hgk : 2 * ((2 + t' - 1) * (1 + k') + (1 + k') - 1) ≤
      (2 + t' - 1) * ((1 + k') * (1 + k' + 1)) := by
    have hk_sq : k' ≤ k' * k' := Nat.le_mul_self k'
    have hge1 : 1 ≤ (1 + t') * (1 + k') + (1 + k') := by nlinarith
    have hmul : 2 * ((1 + t') * (1 + k') + (1 + k') - 1) =
        2 * (1 + t') * (1 + k') + 2 * (1 + k') - 2 := by
      have h1' : 2 * ((1 + t') * (1 + k') + (1 + k') - 1) =
          2 * ((1 + t') * (1 + k') + (1 + k')) - 2 := by omega
      have h2' : 2 * ((1 + t') * (1 + k') + (1 + k')) =
          2 * (1 + t') * (1 + k') + 2 * (1 + k') := by ring
      omega
    have hcore : 2 * (1 + t') * (1 + k') + 2 * (1 + k') ≤
        (1 + t') * ((1 + k') * (1 + k' + 1)) + 2 := by nlinarith
    have hsimp : 2 + t' - 1 = 1 + t' := by omega
    rw [hsimp, hmul]; omega
  have hstep : 2 * ((2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
      (2 + t' - 1) * (1 + k') + (1 + k') - 1) ≤ (2 + t' - 1) * (d * (d + 1)) := by
    have hlhs : 2 * ((2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
        (2 + t' - 1) * (1 + k') + (1 + k') - 1) =
        (2 + t' - 1) * (2 * (d * (d + 1) / 2) - 2 * ((1 + k') * (1 + k' + 1) / 2)) +
        2 * ((2 + t' - 1) * (1 + k') + (1 + k') - 1) := by
      have : (2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
          (2 + t' - 1) * (1 + k') + (1 + k') - 1 =
          (2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
          ((2 + t' - 1) * (1 + k') + (1 + k') - 1) := by omega
      rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 + t' - 1), Nat.mul_assoc,
        Nat.mul_sub]
    rw [hlhs, h2d, h2k]
    have hsub : (2 + t' - 1) * (d * (d + 1) - (1 + k') * (1 + k' + 1)) +
        (2 + t' - 1) * ((1 + k') * (1 + k' + 1)) = (2 + t' - 1) * (d * (d + 1)) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h1]
    omega
  have hfinal : (2 + t' - 1) * (d * (d + 1)) ≤ 2 * ((2 + t' - 1) * d ^ 2) := by
    calc (2 + t' - 1) * (d * (d + 1)) ≤ (2 + t' - 1) * (2 * d ^ 2) :=
          Nat.mul_le_mul_left _ hsq
      _ = 2 * ((2 + t' - 1) * d ^ 2) := by ring
  omega

private theorem tri_succ_pigeon (k : ℕ) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
  have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private theorem exists_maximal_consistent_pigeon {M N : ℕ} (F : List (PigeonAssign M N))
    (A : Finset (Fin F.length)) :
    ∃ sub ⊆ A,
      (∀ i ∈ sub, ∀ j ∈ sub, (F.get i).Consistent (F.get j)) ∧
      (∀ j ∈ A, j ∉ sub → ∃ i ∈ sub, ¬ (F.get i).Consistent (F.get j)) := by
  classical
  let P : Finset (Fin F.length) → Prop :=
    fun sub => sub ⊆ A ∧ ∀ i ∈ sub, ∀ j ∈ sub, (F.get i).Consistent (F.get j)
  let cands : Finset (Finset (Fin F.length)) := A.powerset.filter P
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A),
      Finset.empty_subset A, fun _ h => nomatch h⟩⟩
  obtain ⟨sub, hsub_cands, hsub_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨_, hsubA, hsub_cons⟩ := Finset.mem_filter.mp hsub_cands
  refine ⟨sub, hsubA, hsub_cons, fun j hjA hjsub => ?_⟩
  by_contra hno
  push Not at hno
  let sub' := insert j sub
  have hsub'A : sub' ⊆ A := Finset.insert_subset hjA hsubA
  have hsub'_cons : ∀ a ∈ sub', ∀ b ∈ sub', (F.get a).Consistent (F.get b) := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact PigeonAssign.consistent_refl _
    · exact PigeonAssign.consistent_symm (hno b hb')
    · exact hno a ha'
    · exact hsub_cons a ha' b hb'
  have hle := hsub_max sub' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hsub'A, hsub'A, hsub'_cons⟩)
  rw [Finset.card_insert_of_notMem hjsub] at hle
  omega

private theorem expand_pigeon_vars {M N : ℕ} (F : List (PigeonAssign M N)) (B : ℝ)
    (k' : ℕ) (hk' : 1 ≤ k') :
    ∀ (S : Finset (Fin M)) (W : PigeonAssign M N)
      (_hdisj : Disjoint S W.dom)
      (_hdeg : W.deg + S.card + k' - 1 ≤ N)
      (_hwidth : ∀ i : Fin F.length, W.Consistent (F.get i) →
        ((F.get i).dom \ W.dom).card ≤ k')
      (_hshrink : ∀ i : Fin F.length, W.Consistent (F.get i) →
        ((F.get i).dom \ (W.dom ∪ S)).card ≤ k' - 1),
      (∀ (U' : PigeonAssign M N),
        (∀ p v, W p = some v → U' p = some v) → U'.dom = W.dom ∪ S →
        ∑ i : Fin F.length, matchingProd M N U' (F.get i) ≤ B * matchingEval M N U') →
      ∑ i : Fin F.length, matchingProd M N W (F.get i) ≤ B * matchingEval M N W := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro W _ _ _ _ hbase
    exact hbase W (fun _ _ h => h) (by simp)
  | @insert p S' hpS' ih =>
    intro W hdisj hdeg hwidth hshrink hbase
    have hpW_not : p ∉ W.dom := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self p S')
    have hpW : W p = none := by
      cases h : W p with
      | none => rfl
      | some v => exact False.elim (hpW_not ((W.mem_dom_iff p).mpr ⟨v, h⟩))
    have hdisj' : Disjoint S' W.dom :=
      Finset.disjoint_of_subset_left (Finset.subset_insert p S') hdisj
    have hbranch : ∀ v : Fin N,
        ∑ i : Fin F.length, matchingProd M N (W.extend p v) (F.get i) ≤
          B * matchingEval M N (W.extend p v) := by
      intro v
      let Wv := W.extend p v
      have hdom_v : Wv.dom = insert p W.dom := W.dom_extend p v
      have hdisj_v : Disjoint S' Wv.dom := by
        rw [hdom_v, Finset.disjoint_insert_right]
        exact ⟨hpS', hdisj'⟩
      have hunion_v : Wv.dom ∪ S' = W.dom ∪ insert p S' := by
        rw [hdom_v]; ext q; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hdeg_v : Wv.deg + S'.card + k' - 1 ≤ N := by
        rw [W.deg_extend p v hpW]
        rw [Finset.card_insert_of_notMem hpS'] at hdeg
        omega
      have hcons_v : ∀ i : Fin F.length, Wv.Consistent (F.get i) → W.Consistent (F.get i) :=
        fun i hc => ((W.consistent_extend_iff (F.get i) p v hpW).mp hc).1
      have hwidth_v : ∀ i : Fin F.length, Wv.Consistent (F.get i) →
          ((F.get i).dom \ Wv.dom).card ≤ k' := by
        intro i hc
        have hsub : (F.get i).dom \ Wv.dom ⊆ (F.get i).dom \ W.dom := by
          rw [hdom_v]
          exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert p W.dom)
        exact (Finset.card_le_card hsub).trans (hwidth i (hcons_v i hc))
      have hshrink_v : ∀ i : Fin F.length, Wv.Consistent (F.get i) →
          ((F.get i).dom \ (Wv.dom ∪ S')).card ≤ k' - 1 := by
        intro i hc; rw [hunion_v]; exact hshrink i (hcons_v i hc)
      refine ih Wv hdisj_v hdeg_v hwidth_v hshrink_v fun U' hsub hdomU' => ?_
      refine hbase U' (fun q w hqw => ?_) (by rw [hdomU', hunion_v])
      have hqp : q ≠ p := fun heq => by subst heq; simp [hpW] at hqw
      exact hsub q w (by simp [Wv, PigeonAssign.extend, Function.update_of_ne hqp, hqw])
    have hsplit : ∀ i : Fin F.length,
        matchingProd M N W (F.get i) =
          ∑ v : Fin N, matchingProd M N (W.extend p v) (F.get i) := by
      intro i
      by_cases hci : W.Consistent (F.get i)
      · symm
        apply sum_matchingProd_extend M N W (F.get i) p hpW
        by_cases hpi : ((F.get i) p).isSome
        · exact Or.inr hpi
        · left
          rw [PigeonAssign.deg, PigeonAssign.dom_merge, ← Finset.union_sdiff_self_eq_union,
            Finset.card_union_of_disjoint Finset.disjoint_sdiff]
          have hcardW : W.dom.card = W.deg := rfl
          rw [hcardW]
          rw [Finset.card_insert_of_notMem hpS'] at hdeg
          by_cases hS' : S' = ∅
          · subst hS'
            have hs := hshrink i hci
            have hnot_in : p ∉ (F.get i).dom := by
              simp only [PigeonAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hpi
            have heq_sd : (F.get i).dom \ (W.dom ∪ insert p ∅) = (F.get i).dom \ W.dom := by
              ext q; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                Finset.notMem_empty, or_false]
              constructor
              · rintro ⟨hq, hno⟩; exact ⟨hq, fun h => hno (Or.inl h)⟩
              · rintro ⟨hq, hno⟩
                refine ⟨hq, fun h => ?_⟩
                rcases h with h | rfl
                · exact hno h
                · exact hnot_in hq
            rw [heq_sd] at hs
            simp only [Finset.card_empty] at hdeg
            omega
          · have hpos : 1 ≤ S'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
            have hw := hwidth i hci
            omega
      · have hzero : ∀ v : Fin N, matchingProd M N (W.extend p v) (F.get i) = 0 := by
          intro v
          have hnc : ¬ (W.extend p v).Consistent (F.get i) := fun h =>
            hci ((W.consistent_extend_iff (F.get i) p v hpW).mp h).1
          unfold matchingProd
          simp only [hnc, ↓reduceIte]
        rw [Finset.sum_congr rfl fun v _ => hzero v, Finset.sum_const_zero]
        unfold matchingProd
        simp only [hci, ↓reduceIte]
    have hW_sum : ∑ v : Fin N, matchingEval M N (W.extend p v) = matchingEval M N W :=
      sum_matchingEval_extend M N W p hpW (by
        rw [Finset.card_insert_of_notMem hpS'] at hdeg; omega)
    calc ∑ i : Fin F.length, matchingProd M N W (F.get i)
        = ∑ i : Fin F.length, ∑ v : Fin N, matchingProd M N (W.extend p v) (F.get i) :=
          Finset.sum_congr rfl fun i _ => hsplit i
      _ = ∑ v : Fin N, ∑ i : Fin F.length, matchingProd M N (W.extend p v) (F.get i) :=
          Finset.sum_comm
      _ ≤ ∑ v : Fin N, B * matchingEval M N (W.extend p v) :=
          Finset.sum_le_sum fun v _ => hbranch v
      _ = B * ∑ v : Fin N, matchingEval M N (W.extend p v) := (Finset.mul_sum _ _ _).symm
      _ = B * matchingEval M N W := by rw [hW_sum]

/-- Pigeon-alphabet version of Lemma `lem:decision-tree-bound` (`main.tex:1058`) for the matching
pseudodistribution: if `F` is a list of partial pigeon assignments of degree `≤ d` with no `t`
pairwise consistent entries and `(t - 1) * d ^ 2 ≤ N`, then
`∑_{σ ∈ F} matchingEval M N σ ≤ t - 1`. -/
theorem sum_matchingEval_le_of_tInconsistent {M N d t : ℕ} (ht : 2 ≤ t)
    (hN : (t - 1) * d ^ 2 ≤ N)
    (F : List (PigeonAssign M N)) (hF_deg : ∀ σ ∈ F, σ.deg ≤ d)
    (hF_incons : ∀ (idx : Finset (Fin F.length)), idx.card = t →
      ∃ i ∈ idx, ∃ j ∈ idx, ¬ (F.get i).Consistent (F.get j)) :
    (F.map (matchingEval M N)).sum ≤ ((t - 1 : ℕ) : ℝ) := by
  classical
  have hmain : ∀ k : ℕ, k ≤ d →
      ∀ (U : PigeonAssign M N),
        U.deg ≤ (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) →
        (∀ i : Fin F.length, U.Consistent (F.get i) → ((F.get i).dom \ U.dom).card ≤ k) →
        ∑ i : Fin F.length, matchingProd M N U (F.get i) ≤
          ((t - 1 : ℕ) : ℝ) * matchingEval M N U := by
    intro k
    induction k with
    | zero =>
      intro _ U _ hwidth
      let A : Finset (Fin F.length) := Finset.univ.filter fun i => U.Consistent (F.get i)
      have hsubU : ∀ i ∈ A, ∀ p v, F.get i p = some v → U p = some v := by
        intro i hi p v hpv
        have hc : U.Consistent (F.get i) := (Finset.mem_filter.mp hi).2
        have hzero : ((F.get i).dom \ U.dom).card = 0 := Nat.eq_zero_of_le_zero (hwidth i hc)
        have hdom_sub : (F.get i).dom ⊆ U.dom :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
        have hpU : p ∈ U.dom := hdom_sub (((F.get i).mem_dom_iff p).mpr ⟨v, hpv⟩)
        obtain ⟨u, hu⟩ := (U.mem_dom_iff p).mp hpU
        have heq := hc p u v hu hpv
        rwa [← heq]
      have hA_card : A.card ≤ t - 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨idx, hidx_sub, hidx_card⟩ := Finset.exists_subset_card_eq (show t ≤ A.card by omega)
        obtain ⟨i, hi, j, hj, hinc⟩ := hF_incons idx hidx_card
        refine hinc fun p v₁ v₂ h1 h2 => ?_
        have hu1 := hsubU i (hidx_sub hi) p v₁ h1
        have hu2 := hsubU j (hidx_sub hj) p v₂ h2
        exact Option.some.inj (hu1.symm.trans hu2)
      have hterm : ∀ i : Fin F.length,
          matchingProd M N U (F.get i) = if i ∈ A then matchingEval M N U else 0 := by
        intro i
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte]
          have hc : U.Consistent (F.get i) := (Finset.mem_filter.mp hi).2
          have hmerge : U.merge (F.get i) = U := by
            funext p
            cases h1 : U p with
            | some v => simp [PigeonAssign.merge, h1]
            | none =>
              cases h2 : F.get i p with
              | none => simp [PigeonAssign.merge, h1, h2]
              | some v =>
                have := hsubU i hi p v h2
                simp [h1] at this
          unfold matchingProd
          simp only [hc, ↓reduceIte, hmerge]
        · simp only [hi, ↓reduceIte]
          have hnc : ¬ U.Consistent (F.get i) := fun hc => hi (Finset.mem_filter.mpr ⟨by simp, hc⟩)
          unfold matchingProd
          simp only [hnc, ↓reduceIte]
      calc ∑ i : Fin F.length, matchingProd M N U (F.get i)
          = ∑ i : Fin F.length, if i ∈ A then matchingEval M N U else 0 :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = (A.card : ℝ) * matchingEval M N U := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t - 1 : ℕ) : ℝ) * matchingEval M N U :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) (matchingEval_nonneg M N U)
    | succ k ih =>
      intro hkd U hUdeg hwidth
      let A : Finset (Fin F.length) := Finset.univ.filter fun i => U.Consistent (F.get i)
      obtain ⟨sub, hsubA, hsub_cons, hsub_max⟩ := exists_maximal_consistent_pigeon F A
      have hsub_card : sub.card ≤ t - 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨idx, hidx_sub, hidx_card⟩ :=
          Finset.exists_subset_card_eq (show t ≤ sub.card by omega)
        obtain ⟨i, hi, j, hj, hinc⟩ := hF_incons idx hidx_card
        exact hinc (hsub_cons i (hidx_sub hi) j (hidx_sub hj))
      let S : Finset (Fin M) := sub.biUnion fun i => (F.get i).dom \ U.dom
      have hdisj : Disjoint S U.dom := by
        rw [Finset.disjoint_left]
        intro p hp
        obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
        exact (Finset.mem_sdiff.mp hpi).2
      have hScard : S.card ≤ (t - 1) * (k + 1) := by
        calc S.card ≤ ∑ i ∈ sub, ((F.get i).dom \ U.dom).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ sub, (k + 1) := Finset.sum_le_sum fun i hi =>
                hwidth i (Finset.mem_filter.mp (hsubA hi)).2
          _ = sub.card * (k + 1) := by simp
          _ ≤ (t - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hsub_card
      have hdeg_step : U.deg + S.card + (k + 1) - 1 ≤ N := by
        have hbud := round_budget_pigeon t d (k + 1) ht (by omega) hkd
        have hcomb : U.deg + S.card + (k + 1) - 1 ≤
            (t - 1) * (d * (d + 1) / 2 - (k + 1) * (k + 1 + 1) / 2) +
              (t - 1) * (k + 1) + (k + 1) - 1 := by omega
        exact hcomb.trans (hbud.trans hN)
      have hshrink : ∀ i : Fin F.length, U.Consistent (F.get i) →
          ((F.get i).dom \ (U.dom ∪ S)).card ≤ k := by
        intro i hci
        have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        by_cases hemp : (F.get i).dom \ U.dom = ∅
        · have hsub : (F.get i).dom \ (U.dom ∪ S) ⊆ (F.get i).dom \ U.dom :=
            Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
          rw [hemp, Finset.subset_empty] at hsub
          rw [hsub, Finset.card_empty]
          exact Nat.zero_le k
        · have hinter : ∃ p, p ∈ (F.get i).dom \ U.dom ∧ p ∈ S := by
            by_cases hi_sub : i ∈ sub
            · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              exact ⟨p, hp, Finset.mem_biUnion.mpr ⟨i, hi_sub, hp⟩⟩
            · obtain ⟨j, hj_sub, hinc⟩ := hsub_max i hiA hi_sub
              have hcj : U.Consistent (F.get j) := (Finset.mem_filter.mp (hsubA hj_sub)).2
              unfold PigeonAssign.Consistent at hinc
              push Not at hinc
              obtain ⟨p, v₁, v₂, h1, h2, hne⟩ := hinc
              have hpU : p ∉ U.dom := by
                intro hpU
                obtain ⟨u, hu⟩ := (U.mem_dom_iff p).mp hpU
                have e1 := hcj p u v₁ hu h1
                have e2 := hci p u v₂ hu h2
                exact hne (e1.symm.trans e2)
              refine ⟨p, Finset.mem_sdiff.mpr ⟨((F.get i).mem_dom_iff p).mpr ⟨v₂, h2⟩, hpU⟩,
                Finset.mem_biUnion.mpr ⟨j, hj_sub,
                  Finset.mem_sdiff.mpr ⟨((F.get j).mem_dom_iff p).mpr ⟨v₁, h1⟩, hpU⟩⟩⟩
          obtain ⟨p, hp1, hpS⟩ := hinter
          have hsub : (F.get i).dom \ (U.dom ∪ S) ⊆ ((F.get i).dom \ U.dom).erase p := by
            intro q hq
            rw [Finset.mem_sdiff, Finset.mem_union] at hq
            rw [Finset.mem_erase, Finset.mem_sdiff]
            refine ⟨fun hqp => hq.2 (Or.inr (hqp ▸ hpS)), hq.1, fun hqU => hq.2 (Or.inl hqU)⟩
          have hcard_lt : ((F.get i).dom \ (U.dom ∪ S)).card ≤
              ((F.get i).dom \ U.dom).card - 1 := by
            calc ((F.get i).dom \ (U.dom ∪ S)).card
                ≤ (((F.get i).dom \ U.dom).erase p).card := Finset.card_le_card hsub
              _ = ((F.get i).dom \ U.dom).card - 1 := Finset.card_erase_of_mem hp1
          have hw := hwidth i hci
          omega
      refine expand_pigeon_vars F ((t - 1 : ℕ) : ℝ) (k + 1) (by omega) S U hdisj hdeg_step
        hwidth (by simpa using hshrink) fun U' hsub hdomU' => ?_
      have hU'_deg : U'.deg ≤ (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) := by
        rw [PigeonAssign.deg, hdomU', Finset.card_union_of_disjoint hdisj.symm]
        have htri := tri_succ_pigeon k
        have hle_tri : (k + 1) * (k + 2) / 2 ≤ d * (d + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hkd (Nat.add_le_add_right hkd 1))
        have hdiff_eq : (d * (d + 1) / 2 - (k + 1) * (k + 2) / 2) + (k + 1) =
            d * (d + 1) / 2 - k * (k + 1) / 2 := by omega
        have hcardU : U.dom.card = U.deg := rfl
        rw [hcardU]
        calc U.deg + S.card
            ≤ (t - 1) * (d * (d + 1) / 2 - (k + 1) * (k + 2) / 2) + (t - 1) * (k + 1) :=
              Nat.add_le_add hUdeg hScard
          _ = (t - 1) * ((d * (d + 1) / 2 - (k + 1) * (k + 2) / 2) + (k + 1)) := by
              rw [← Nat.mul_add]
          _ = (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) := by rw [hdiff_eq]
      have hU'_width : ∀ i : Fin F.length, U'.Consistent (F.get i) →
          ((F.get i).dom \ U'.dom).card ≤ k := by
        intro i hci'
        have hci : U.Consistent (F.get i) :=
          fun p v₁ v₂ h1 h2 => hci' p v₁ v₂ (hsub p v₁ h1) h2
        rw [hdomU']
        exact hshrink i hci
      exact ih (by omega) U' hU'_deg hU'_width
  have hres := hmain d le_rfl PigeonAssign.empty
    (by simp [PigeonAssign.deg_empty])
    (fun i _ => by
      have : (F.get i).dom \ (PigeonAssign.empty : PigeonAssign M N).dom = (F.get i).dom := by
        simp [PigeonAssign.dom_empty]
      rw [this]
      exact hF_deg _ (List.get_mem F i))
  rw [matchingEval_empty, mul_one] at hres
  have hlist : (F.map (matchingEval M N)).sum =
      ∑ i : Fin F.length, matchingProd M N PigeonAssign.empty (F.get i) := by
    rw [Fin.sum_univ_def]
    have hmap : F.map (matchingEval M N) =
        (List.finRange F.length).map (fun i => matchingProd M N PigeonAssign.empty (F.get i)) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp [matchingProd, PigeonAssign.consistent_empty_left, PigeonAssign.merge_empty_left]
    rw [hmap]
  rw [hlist]
  exact hres


end Papers.arxiv_2401_12604
