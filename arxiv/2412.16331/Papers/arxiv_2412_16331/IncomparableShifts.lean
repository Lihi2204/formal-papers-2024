module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, "Efficient points in a sum of
   sets of alternatives", arXiv:2412.16331, https://arxiv.org/abs/2412.16331. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16331.Defs
public import Papers.arxiv_2412_16331.SumEquality
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Incomparable Perturbations and Failure of Sum Equality

This module formalizes the second half of Section 3 and Section 5 (Appendix) of Anas Mifrani,
*Efficient points in a sum of sets of alternatives* (`arXiv:2412.16331`), addressing perturbations
`B` whose nonzero elements are all incomparable to $0_G$:

- System inconsistency results for purely incomparable shifts: `prop1rep`, `HasCycleS1`,
  `hasCycleS1_iff_simple`, `prop2`, `prop1`, `HasCycleS2`, `prop3_word` (the general non-abelian
  list-sum form), `prop3_comm` (the abelian multiplicity form), `prop_revision_1`, and
  `prop_revision_2`, yielding failure of $\mathscr{E}(A + B) = \mathscr{E}(A)$ for finite nonempty
  `A` (`rem_prop1_singleton`, `thm5`, `thm6`).
- System inconsistency results when $0_G \in B$ alongside incomparable shifts: `prop4` and
  `prop4_gen`, together with `thm7` and `thm8` (proved in full generality without requiring
  `IsStable R A`).

## Main declarations

- `Papers.arxiv_2412_16331.prop1rep`, `Papers.arxiv_2412_16331.rem_prop1_singleton`,
  `Papers.arxiv_2412_16331.HasCycleS1`, `Papers.arxiv_2412_16331.hasCycleS1_iff_simple`,
  `Papers.arxiv_2412_16331.prop2`, `Papers.arxiv_2412_16331.prop1`,
  `Papers.arxiv_2412_16331.thm5`.
- `Papers.arxiv_2412_16331.HasCycleS2`, `Papers.arxiv_2412_16331.prop3_word`,
  `Papers.arxiv_2412_16331.prop3_comm`, `Papers.arxiv_2412_16331.prop_revision_1`,
  `Papers.arxiv_2412_16331.prop_revision_2`, `Papers.arxiv_2412_16331.thm6`.
- `Papers.arxiv_2412_16331.prop4`, `Papers.arxiv_2412_16331.prop4_gen`,
  `Papers.arxiv_2412_16331.thm7`, `Papers.arxiv_2412_16331.thm8`.

## Source correspondence

- Section 3 (`sn-article.tex`, lines 463–796): `prop1rep`, `rem_prop1_singleton`, `HasCycleS1`,
  `hasCycleS1_iff_simple`, `prop2`, `prop1`, `thm5`.
- Section 3 & Section 5 (`sn-article.tex`, lines 800–868, 1211–1299): `HasCycleS2`, `prop3_word`,
  `prop3_comm`, `prop_revision_1`, `prop_revision_2`, `thm6`.
- Section 3 & Section 5 (`sn-article.tex`, lines 889–1177, 1301–1468): `prop4`, `prop4_gen`,
  `thm7`, `thm8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_16331

open Order
open scoped Pointwise

/-! ### Cycle, word-iteration, and enumeration helpers -/

section Helpers

private lemma exists_iterate_cycle {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    ∃ (x : α) (p : ℕ), 0 < p ∧ f^[p] x = x := by
  have : Fintype α := Fintype.ofFinite α
  let x₀ : α := Classical.arbitrary α
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    simp
  obtain ⟨u, v, huv, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card α + 1) ↦ f^[t.1] x₀) hlt
  have hne : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨f^[u.1] x₀, v.1 - u.1, Nat.sub_pos_of_lt h, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact heq.symm
  · refine ⟨f^[v.1] x₀, u.1 - v.1, Nat.sub_pos_of_lt h, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact heq

private lemma iterate_eq_add_list {G α : Type*} [AddGroup G] (a : α → G) (f : α → α)
    (w : α → G) (hEq : ∀ x, a x = a (f x) + w x) :
    ∀ (t : ℕ) (x : α), ∃ L : List G,
      L.length = t ∧ (∀ g ∈ L, ∃ y, g = w y) ∧ a x = a (f^[t] x) + L.sum := by
  intro t
  induction t with
  | zero =>
    intro x
    exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
  | succ t ih =>
    intro x
    obtain ⟨L, hlen, hmem, hsum⟩ := ih x
    refine ⟨w (f^[t] x) :: L, by simp [hlen], ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨f^[t] x, rfl⟩
      · exact hmem g hg'
    · rw [Function.iterate_succ_apply', List.sum_cons, ← add_assoc, ← hEq (f^[t] x), hsum]

private lemma false_of_strictPart_add_list {G : Type*} [AddGroup G] {R : G → G → Prop}
    {B : Set G} (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (hP4 : IsPropP4 R B) {ι : Type*} [Finite ι] [Nonempty ι]
    (a : ι → G) (f : ι → ι) (w : ι → List G)
    (hwNe : ∀ x, w x ≠ []) (hwMem : ∀ x, ∀ g ∈ w x, g ∈ B)
    (hwI : ∀ x, ∀ g ∈ w x, incomp R g 0)
    (hRel : ∀ x, StrictPart R (a (f x) + (w x).sum) (a x)) : False := by
  have : IsTrans G R := ⟨hTrans⟩
  have hIter : ∀ (t : ℕ), 0 < t → ∀ x : ι, ∃ L : List G,
      L ≠ [] ∧ (∀ g ∈ L, g ∈ B) ∧ (∀ g ∈ L, incomp R g 0) ∧
        StrictPart R (a (f^[t] x) + L.sum) (a x) := by
    intro t ht
    induction t with
    | zero => exact (Nat.not_lt_zero 0 ht).elim
    | succ t ih =>
      intro x
      cases t with
      | zero =>
        exact ⟨w x, hwNe x, hwMem x, hwI x, by simpa using hRel x⟩
      | succ t' =>
        obtain ⟨L, hLne, hLmem, hLI, hLrel⟩ := ih (Nat.succ_pos t') x
        let y := f^[t' + 1] x
        have hy : StrictPart R (a (f y) + (w y).sum) (a y) := hRel y
        have hy' : StrictPart R ((a (f y) + (w y).sum) + L.sum) (a y + L.sum) :=
          (isIsotone_strictPart hIso).add_right L.sum hy
        rw [add_assoc, ← List.sum_append] at hy'
        refine ⟨w y ++ L, List.append_ne_nil_of_right_ne_nil _ hLne, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact hwMem y g hg1
          · exact hLmem g hg2
        · intro g hg
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact hwI y g hg1
          · exact hLI g hg2
        · rw [Function.iterate_succ_apply']
          exact hy'.trans hLrel
  obtain ⟨x, p, hpPos, hx⟩ := exists_iterate_cycle f
  obtain ⟨L, hLne, hLmem, hLI, hLrel⟩ := hIter p hpPos x
  rw [hx] at hLrel
  have hSum : StrictPart R L.sum 0 := by
    simpa [neg_add_cancel_left] using (isIsotone_strictPart hIso).add_left (-a x) hLrel
  obtain ⟨g, hgL, hgR⟩ := (isPropP4_iff_list.mp hP4) L hLne hLmem hSum.1
  exact (hLI g hgL).1 hgR

private lemma false_of_cycle_add_eq {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hRefl : ∀ x, R x x) (hP4 : IsPropP4 R B) {α : Type*} [Finite α] [Nonempty α]
    (a : α → G) (f : α → α) (w : α → G) (hwMem : ∀ y, w y ∈ B)
    (hwI : ∀ y, incomp R (w y) 0) (hEq : ∀ y, a y = a (f y) + w y) : False := by
  obtain ⟨x, p, hpPos, hx⟩ := exists_iterate_cycle f
  obtain ⟨L, hlen, hmem, hsum⟩ := iterate_eq_add_list a f w hEq p x
  rw [hx] at hsum
  have hL0 : L.sum = 0 := left_eq_add.mp hsum
  have hLne : L ≠ [] := List.ne_nil_of_length_pos (hlen ▸ hpPos)
  have hLmem : ∀ g ∈ L, g ∈ B := by
    intro g hg
    obtain ⟨y, rfl⟩ := hmem g hg
    exact hwMem y
  obtain ⟨g, hgL, hgR⟩ := (isPropP4_iff_list.mp hP4) L hLne hLmem (hL0 ▸ hRefl 0)
  obtain ⟨y, rfl⟩ := hmem g hgL
  exact (hwI y).1 hgR

private lemma enum_stable_set {G : Type*} {A : Set G} (hAfin : A.Finite) (hAne : A.Nonempty) :
    ∃ (n : ℕ) (a : Fin (n + 1) → G),
      (∀ i, a i ∈ A) ∧ ∀ x ∈ A, ∃ i, a i = x := by
  classical
  let S : Finset G := hAfin.toFinset
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨hAne.some, hAfin.mem_toFinset.mpr
    hAne.some_mem⟩
  cases hc : S.card with
  | zero => omega
  | succ n =>
    let e : S ≃ Fin (n + 1) := S.equivFinOfCardEq hc
    refine ⟨n, fun i ↦ (e.symm i).1, fun i ↦ hAfin.mem_toFinset.mp (e.symm i).2, ?_⟩
    intro x hx
    exact ⟨e ⟨x, hAfin.mem_toFinset.mpr hx⟩, by simp⟩

end Helpers

/-! ### Single incomparable shift: `prop1rep`, `prop2`, `prop1`, and `thm5` -/

section SingleIncompShift

/-- Inconsistency of the equality-cycle system for a single incomparable shift `b ∈ B`. -/
theorem prop1rep {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hRefl : ∀ x, R x x) (hP4 : IsPropP4 R B)
    {n : ℕ} (a : Fin (n + 1) → G) (j : Fin (n + 1) → Fin (n + 1))
    {b : G} (hb : b ∈ B) (hEq : ∀ i, a i = a (j i) + b) (hbI : incomp R b 0) : False :=
  false_of_cycle_add_eq hRefl hP4 a j (fun _ ↦ b) (fun _ ↦ hb) (fun _ ↦ hbI) hEq

/-- Remark on singletons: for any singleton `A = {a}`, reflexivity and `incomp R b 0` already
imply `efficientSet R ({a} + {b}) ≠ efficientSet R {a}`. -/
theorem rem_prop1_singleton {G : Type*} [AddGroup G] {R : G → G → Prop}
    (hRefl : ∀ x, R x x) {a b : G} (hbI : incomp R b 0) :
    efficientSet R ({a} + {b}) ≠ efficientSet R {a} := by
  rw [Set.singleton_add_singleton, efficientSet_singleton, efficientSet_singleton]
  intro hEq
  have ha : a + b = a := Set.singleton_eq_singleton_iff.mp hEq
  have hb0 : b = 0 := add_eq_left.mp ha
  exact (hb0 ▸ hbI).1 (hRefl 0)

/-- Cycle condition for the first `k` equations of the mixed equality-dominance system with
a single shift. -/
def HasCycleS1 {k n : ℕ} (hk : k ≤ n) (j : Fin k → Fin n) : Prop :=
  ∃ (r : ℕ) (l : Fin (r + 1) → Fin k),
    ∀ t : Fin (r + 1),
      j (l t) = Fin.castLE hk (l ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩)

/-- Definitional equality for `HasCycleS1`. -/
theorem hasCycleS1_def {k n : ℕ} (hk : k ≤ n) (j : Fin k → Fin n) :
    HasCycleS1 hk j = (∃ (r : ℕ) (l : Fin (r + 1) → Fin k),
      ∀ t : Fin (r + 1),
        j (l t) = Fin.castLE hk (l ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩)) :=
  rfl

/-- Characterization of `HasCycleS1`. -/
@[simp, grind =]
lemma hasCycleS1_iff {k n : ℕ} {hk : k ≤ n} {j : Fin k → Fin n} :
    HasCycleS1 hk j ↔ ∃ (r : ℕ) (l : Fin (r + 1) → Fin k),
      ∀ t : Fin (r + 1),
        j (l t) = Fin.castLE hk (l ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩) :=
  Iff.rfl

/-- `HasCycleS1` holds if and only if there is a simple cycle (injective vertex sequence) of length
`r + 1 ≤ k`, matching the `r ≤ k` definition in the source. -/
theorem hasCycleS1_iff_simple {k n : ℕ} {hk : k ≤ n} {j : Fin k → Fin n} :
    HasCycleS1 hk j ↔ ∃ r < k, ∃ l : Fin (r + 1) → Fin k, Function.Injective l ∧
      ∀ t : Fin (r + 1),
        j (l t) = Fin.castLE hk (l ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩) := by
  classical
  refine ⟨fun hCyc ↦ ?_, fun ⟨_, _, l, _, hl⟩ ↦ ⟨_, l, hl⟩⟩
  let P : ℕ → Prop := fun r ↦ ∃ l : Fin (r + 1) → Fin k, ∀ t : Fin (r + 1),
    j (l t) = Fin.castLE hk (l ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩)
  let m := Nat.find (hasCycleS1_iff.mp hCyc : ∃ r, P r)
  obtain ⟨l, hl⟩ := Nat.find_spec (hasCycleS1_iff.mp hCyc : ∃ r, P r)
  have hinj : Function.Injective l := by
    have hshort : ∀ u v : Fin (m + 1), u < v → l u = l v → False := by
      intro u v hlt huv
      have hpos : 0 < v.1 - u.1 := Nat.sub_pos_of_lt hlt
      let r' : ℕ := v.1 - u.1 - 1
      have hr' : r' + 1 = v.1 - u.1 := Nat.sub_add_cancel hpos
      have hr'lt : r' < m := by omega
      refine Nat.find_min (hasCycleS1_iff.mp hCyc : ∃ r, P r) hr'lt
        ⟨fun t : Fin (r' + 1) ↦ l ⟨u.1 + t.1, by omega⟩, fun t ↦ ?_⟩
      have hstep := hl ⟨u.1 + t.1, by omega⟩
      have hidx₁ : (⟨(u.1 + t.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :
          Fin (m + 1)) = ⟨u.1 + t.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [show (⟨u.1 + t.1, by omega⟩ : Fin (m + 1)).1 = u.1 + t.1 from rfl, hidx₁] at hstep
      rw [hstep]
      congr 1
      by_cases hlast : t.1 = r'
      · have hmod : (t.1 + 1) % (r' + 1) = 0 := by rw [hlast, Nat.mod_self]
        have hu : (⟨u.1 + (t.1 + 1) % (r' + 1), by omega⟩ : Fin (m + 1)) = u :=
          Fin.ext (by simp [hmod])
        have hv : (⟨u.1 + t.1 + 1, by omega⟩ : Fin (m + 1)) = v :=
          Fin.ext (by dsimp only; rw [hlast, add_assoc, hr', Nat.add_sub_of_le hlt.le])
        dsimp only
        rw [hu, hv, huv]
      · have hlt' : t.1 + 1 < r' + 1 := by omega
        have hmod : (t.1 + 1) % (r' + 1) = t.1 + 1 := Nat.mod_eq_of_lt hlt'
        exact congrArg l (Fin.ext (by simp [hmod, add_assoc]))
    intro u v huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact (hshort u v hlt huv).elim
    · rfl
    · exact (hshort v u hgt huv.symm).elim
  have hcard : m + 1 ≤ k := by
    simpa using Fintype.card_le_of_injective l hinj
  exact ⟨m, by omega, l, hinj, hl⟩

private lemma exists_escape_word {G : Type*} [AddGroup G] {n k m : ℕ} (hkn : k < n)
    (a : Fin n → G) (j : Fin k → Fin n) (s : Fin k → Fin m) (b : Fin m → G)
    (hEq : ∀ i : Fin k, a (Fin.castLE hkn.le i) = a (j i) + b (s i))
    (hNoCycle : ¬ HasCycleS1 hkn.le j) :
    ∀ i : Fin k, ∃ j' : Fin n, k ≤ j'.1 ∧ ∃ L : List (Fin m), L ≠ [] ∧
      a (Fin.castLE hkn.le i) = a j' + (L.map b).sum := by
  classical
  let step : Fin n → Fin n := fun x ↦ if hx : x.1 < k then j ⟨x.1, hx⟩ else x
  intro i
  let seq : ℕ → Fin n := fun t ↦ step^[t] (Fin.castLE hkn.le i)
  have hEx : ∃ t : ℕ, k ≤ (seq t).1 := by
    by_contra hAll
    push Not at hAll
    let l : ℕ → Fin k := fun t ↦ ⟨(seq t).1, hAll t⟩
    have hlstep : ∀ t : ℕ, j (l t) = Fin.castLE hkn.le (l (t + 1)) := by
      intro t
      have h1 : Fin.castLE hkn.le (l (t + 1)) = seq (t + 1) := Fin.ext rfl
      rw [h1]
      have h2 : seq (t + 1) = step (seq t) := Function.iterate_succ_apply' step t _
      rw [h2]
      dsimp [step]
      split_ifs with hlt
      · rfl
      · exact (hlt (hAll t)).elim
    have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    obtain ⟨u, v, huv, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (k + 1) ↦ l t.1) hcard
    have hne : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
    have hcyc : ∀ u₀ v₀ : ℕ, u₀ < v₀ → l u₀ = l v₀ → HasCycleS1 hkn.le j := by
      intro u₀ v₀ hlt hlu
      have hpos : 0 < v₀ - u₀ := Nat.sub_pos_of_lt hlt
      let r : ℕ := v₀ - u₀ - 1
      have hr : r + 1 = v₀ - u₀ := Nat.sub_add_cancel hpos
      refine ⟨r, fun t ↦ l (u₀ + t.1), fun t ↦ ?_⟩
      rw [hlstep]
      congr 1
      dsimp only
      by_cases hlast : t.1 = r
      · have hmod : (t.1 + 1) % (r + 1) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod, add_zero]
        have hu : u₀ + t.1 + 1 = v₀ := by omega
        rw [hu, hlu]
      · have hlt' : t.1 + 1 < r + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt', add_assoc]
    rcases lt_or_gt_of_ne hne with h | h
    · exact hNoCycle (hcyc u.1 v.1 h heq)
    · exact hNoCycle (hcyc v.1 u.1 h heq.symm)
  let t₀ : ℕ := Nat.find hEx
  have ht₀Spec : k ≤ (seq t₀).1 := Nat.find_spec hEx
  have ht₀Pos : 0 < t₀ := by
    by_contra h0
    have hz : t₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hk0 : k ≤ i.1 := by simpa [seq, hz] using ht₀Spec
    omega
  have hPrefix : ∀ t ≤ t₀, ∃ L : List (Fin m), L.length = t ∧
      a (Fin.castLE hkn.le i) = a (seq t) + (L.map b).sum := by
    intro t ht
    induction t with
    | zero => exact ⟨[], rfl, by simp [seq]⟩
    | succ t ih =>
      obtain ⟨L, hlen, hsum⟩ := ih (Nat.le_of_succ_le ht)
      have hlt : (seq t).1 < k := Nat.lt_of_not_ge (Nat.find_min hEx ht)
      let i_t : Fin k := ⟨(seq t).1, hlt⟩
      have hcast : Fin.castLE hkn.le i_t = seq t := Fin.ext rfl
      have hnext : seq (t + 1) = j i_t := by
        have h2 : seq (t + 1) = step (seq t) := Function.iterate_succ_apply' step t _
        rw [h2]
        dsimp [step]
        split_ifs
        rfl
      refine ⟨s i_t :: L, by simp [hlen], ?_⟩
      rw [List.map_cons, List.sum_cons, ← add_assoc, hnext, ← hEq i_t, hcast, hsum]
  obtain ⟨L, hlen, hsum⟩ := hPrefix t₀ le_rfl
  exact ⟨seq t₀, ht₀Spec, L, List.ne_nil_of_length_pos (hlen ▸ ht₀Pos), hsum⟩

private lemma list_map_const_sum {G α : Type*} [AddGroup G] (b : G) (L : List α) :
    (L.map fun _ ↦ b).sum = L.length • b := by
  induction L with
  | nil => simp
  | cons _ xs ih => rw [List.map_cons, List.sum_cons, List.length_cons, succ_nsmul', ih]

/-- Variable-elimination lemma for cycle-free single-shift systems: every `a i` with `i < k` is
expressible as `a j' + p • b` for some `j' ≥ k` and `p ≥ 1`. -/
theorem prop2 {G : Type*} [AddGroup G] {n k : ℕ} (hkn : k < n) (a : Fin n → G)
    (j : Fin k → Fin n) (b : G) (hEq : ∀ i : Fin k, a (Fin.castLE hkn.le i) = a (j i) + b)
    (hNoCycle : ¬ HasCycleS1 hkn.le j) :
    ∀ i : Fin k, ∃ j' : Fin n, k ≤ j'.1 ∧ ∃ p : ℕ, 0 < p ∧
      a (Fin.castLE hkn.le i) = a j' + p • b := by
  intro i
  obtain ⟨j', hj', L, hLne, hsum⟩ :=
    exists_escape_word hkn a j (fun _ ↦ (0 : Fin 1)) (fun _ ↦ b) hEq hNoCycle i
  refine ⟨j', hj', L.length, List.length_pos_of_ne_nil hLne, ?_⟩
  rwa [← list_map_const_sum b L]

private lemma false_of_hasCycleS1 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hRefl : ∀ x, R x x) (hP4 : IsPropP4 R B) {n k m : ℕ} (hk : k ≤ n)
    (a : Fin n → G) (j : Fin k → Fin n) (s : Fin k → Fin m) (b : Fin m → G)
    (hb : ∀ r, b r ∈ B) (hEq : ∀ i : Fin k, a (Fin.castLE hk i) = a (j i) + b (s i))
    (hbI : ∀ r, incomp R (b r) 0) (hCyc : HasCycleS1 hk j) : False := by
  obtain ⟨r, l, hl⟩ := hCyc
  let step : Fin (r + 1) → Fin (r + 1) :=
    fun t ↦ ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
  have hStepEq : ∀ t : Fin (r + 1), a (Fin.castLE hk (l t)) = a (Fin.castLE hk (l (step t))) +
      b (s (l t)) := by
    intro t
    rw [hEq (l t), hl t]
  exact false_of_cycle_add_eq hRefl hP4 (fun t ↦ a (Fin.castLE hk (l t))) step
    (fun t ↦ b (s (l t))) (fun t ↦ hb (s (l t))) (fun t ↦ hbI (s (l t))) hStepEq

/-- Inconsistency of the mixed equality-dominance system with a single incomparable shift. -/
theorem prop1 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hIso : IsIsotone R) (hP4 : IsPropP4 R B) {n k : ℕ} (hkn : k < n)
    (a : Fin n → G) (j : Fin k → Fin n) (i : {m : Fin n // k ≤ m.1} → Fin k)
    {b : G} (hb : b ∈ B) (hEq : ∀ t : Fin k, a (Fin.castLE hkn.le t) = a (j t) + b)
    (hRel : ∀ m : {m : Fin n // k ≤ m.1}, StrictPart R (a (Fin.castLE hkn.le (i m))) (a m.1))
    (hbI : incomp R b 0) : False := by
  classical
  by_cases hCyc : HasCycleS1 hkn.le j
  · exact false_of_hasCycleS1 hRefl hP4 hkn.le a j (fun _ ↦ (0 : Fin 1)) (fun _ ↦ b)
      (fun _ ↦ hb) hEq (fun _ ↦ hbI) hCyc
  · have hElim := prop2 hkn a j b hEq hCyc
    let ι := {m : Fin n // k ≤ m.1}
    have : Nonempty ι := ⟨⟨⟨k, hkn⟩, le_rfl⟩⟩
    choose f hf p hpPos hpEq using fun m : ι ↦ hElim (i m)
    let f' : ι → ι := fun m ↦ ⟨f m, hf m⟩
    have hRel' : ∀ m : ι, StrictPart R (a (f' m).1 + (List.replicate (p m) b).sum) (a m.1) := by
      intro m
      rw [List.sum_replicate, ← hpEq m]
      exact hRel m
    refine false_of_strictPart_add_list hTrans hIso hP4 (fun m : ι ↦ a m.1) f'
      (fun m ↦ List.replicate (p m) b) ?_ ?_ ?_ hRel'
    · intro m
      exact List.ne_nil_of_length_pos (by simp [hpPos m])
    · intro m g hg
      rw [(List.mem_replicate.mp hg).2]
      exact hb
    · intro m g hg
      rw [(List.mem_replicate.mp hg).2]
      exact hbI

private lemma exists_fin_partition_of_finite {G : Type*} {A E : Set G}
    (hAfin : A.Finite) (hEA : E ⊆ A) (hEne : E.Nonempty) (hDne : (A \ E).Nonempty) :
    ∃ (n k : ℕ) (hkn : k < n) (a : Fin n → G),
      (∀ t : Fin k, a (Fin.castLE hkn.le t) ∈ E) ∧
      (∀ m : {m : Fin n // k ≤ m.1}, a m.1 ∈ A \ E) ∧
      (∀ x ∈ A, ∃ idx : Fin n, a idx = x) := by
  classical
  have hEfin : E.Finite := hAfin.subset hEA
  have hDfin : (A \ E).Finite := hAfin.sdiff
  let SE : Finset G := hEfin.toFinset
  let SD : Finset G := hDfin.toFinset
  have hSEpos : 0 < SE.card := Finset.card_pos.mpr ⟨hEne.some, hEfin.mem_toFinset.mpr
    hEne.some_mem⟩
  have hSDpos : 0 < SD.card := Finset.card_pos.mpr ⟨hDne.some, hDfin.mem_toFinset.mpr
    hDne.some_mem⟩
  let k : ℕ := SE.card
  let d : ℕ := SD.card
  let n : ℕ := k + d
  have hkn : k < n := Nat.lt_add_of_pos_right hSDpos
  let eE : SE ≃ Fin k := SE.equivFin
  let eD : SD ≃ Fin d := SD.equivFin
  let a : Fin n → G := fun idx ↦
    if h : idx.1 < k then (eE.symm ⟨idx.1, h⟩).1 else (eD.symm ⟨idx.1 - k, by omega⟩).1
  refine ⟨n, k, hkn, a, ?_, ?_, ?_⟩
  · intro t
    have ha : a (Fin.castLE hkn.le t) = (eE.symm ⟨t.1, t.2⟩).1 := by
      dsimp [a]; split_ifs
      · rfl
      · omega
    rw [ha]
    exact hEfin.mem_toFinset.mp (eE.symm ⟨t.1, t.2⟩).2
  · intro m
    have ha : a m.1 = (eD.symm ⟨m.1.1 - k, by omega⟩).1 := by
      dsimp [a]; split_ifs with h
      · exact absurd h (Nat.not_lt.mpr m.2)
      · rfl
    rw [ha]
    exact hDfin.mem_toFinset.mp (eD.symm ⟨m.1.1 - k, by omega⟩).2
  · intro x hxA
    by_cases hxE : x ∈ E
    · let t : Fin k := eE ⟨x, hEfin.mem_toFinset.mpr hxE⟩
      refine ⟨Fin.castLE hkn.le t, ?_⟩
      change (if h : t.1 < k then (eE.symm ⟨t.1, h⟩).1 else _) = x
      split_ifs with h
      · simp [t]
      · exact absurd t.2 h
    · let s : Fin d := eD ⟨x, hDfin.mem_toFinset.mpr ⟨hxA, hxE⟩⟩
      refine ⟨⟨k + s.1, Nat.add_lt_add_left s.2 k⟩, ?_⟩
      have ha : a ⟨k + s.1, Nat.add_lt_add_left s.2 k⟩ =
          (eD.symm ⟨(k + s.1) - k, by omega⟩).1 := by
        dsimp [a]; split_ifs with h
        · exfalso; simp at h
        · rfl
      have hsub : (⟨(k + s.1) - k, by omega⟩ : Fin d) = s :=
        Fin.ext (Nat.add_sub_cancel_left k s.1)
      rw [ha, hsub]
      simp [s]

private lemma step_rel_of_partition {G : Type*} {R : G → G → Prop} {A : Set G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAfin : A.Finite) {n k : ℕ} (hkn : k < n) (a : Fin n → G)
    (haD : ∀ m : {m : Fin n // k ≤ m.1}, a m.1 ∈ A \ efficientSet R A)
    (haSurj : ∀ x ∈ A, ∃ idx : Fin n, a idx = x) :
    ∀ m : {m : Fin n // k ≤ m.1},
      ∃ i : Fin k, StrictPart R (a (Fin.castLE hkn.le i)) (a m.1) := by
  intro m
  obtain ⟨e, heEff, _, heStrict⟩ := thm4_exists_efficient hRefl hTrans hAfin (a m.1) (haD m).1
  have hSP : StrictPart R e (a m.1) := heStrict (haD m).2
  obtain ⟨idx, hidx⟩ := haSurj e heEff.1
  by_cases hidxk : idx.1 < k
  · refine ⟨⟨idx.1, hidxk⟩, ?_⟩
    have hcast : Fin.castLE hkn.le ⟨idx.1, hidxk⟩ = idx := Fin.ext rfl
    rwa [hcast, hidx]
  · exfalso
    have heD := haD ⟨idx, Nat.not_lt.mp hidxk⟩
    rw [hidx] at heD
    exact heD.2 heEff

/-- For a finite nonempty set `A` and a single shift `b` incomparable to `0` under (P1), (P3),
and (P4) on `{b}`, `efficientSet R (A + {b}) ≠ efficientSet R A`. -/
theorem thm5 {G : Type*} [AddGroup G] {R : G → G → Prop} {A : Set G} {b : G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hIso : IsIsotone R) (hP4 : IsPropP4 R {b}) (hAfin : A.Finite)
    (hAne : A.Nonempty) (hbI : incomp R b 0) :
    efficientSet R (A + {b}) ≠ efficientSet R A := by
  classical
  intro hEq
  have hEffSub : efficientSet R A ⊆ A + {b} := hEq ▸ efficientSet_subset R (A + {b})
  by_cases hDne : (A \ efficientSet R A).Nonempty
  · have hEne : (efficientSet R A).Nonempty := thm4_nonempty hRefl hTrans hAfin hAne
    obtain ⟨n, k, hkn, a, haE, haD, haSurj⟩ :=
      exists_fin_partition_of_finite hAfin (efficientSet_subset R A) hEne hDne
    have hStepEq : ∀ t : Fin k, ∃ j : Fin n, a (Fin.castLE hkn.le t) = a j + b := by
      intro t
      obtain ⟨x, hxA, y, hyb, hxy⟩ := Set.mem_add.mp (hEffSub (haE t))
      obtain rfl := Set.mem_singleton_iff.mp hyb
      obtain ⟨idx, hidx⟩ := haSurj x hxA
      exact ⟨idx, by rw [← hxy, hidx]⟩
    choose j hj using hStepEq
    choose i hi using step_rel_of_partition hRefl hTrans hAfin hkn a haD haSurj
    exact prop1 hRefl hTrans hIso hP4 hkn a j i rfl hj hi hbI
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hDne
    obtain ⟨n, a, haA, haSurj⟩ := enum_stable_set hAfin hAne
    have hStepEq : ∀ idx : Fin (n + 1), ∃ j : Fin (n + 1), a idx = a j + b := by
      intro idx
      obtain ⟨x, hxA, y, hyb, hxy⟩ := Set.mem_add.mp (hEffSub (hDne (haA idx)))
      obtain rfl := Set.mem_singleton_iff.mp hyb
      obtain ⟨jdx, hjdx⟩ := haSurj x hxA
      exact ⟨jdx, by rw [← hxy, hjdx]⟩
    choose j hj using hStepEq
    exact prop1rep hRefl hP4 a j rfl hj hbI

end SingleIncompShift

/-! ### Multiple incomparable shifts: `HasCycleS2`, `prop3_word`, `prop3_comm`, and `thm6` -/

section MultiIncompShift

/-- Cycle condition for the first `k` equations of a multi-shift equality-dominance system:
identical to `HasCycleS1` on the index transition map `j : Fin k → Fin n`. -/
def HasCycleS2 {k n : ℕ} (hk : k ≤ n) (j : Fin k → Fin n) : Prop :=
  HasCycleS1 hk j

/-- Definitional equality for `HasCycleS2`. -/
theorem hasCycleS2_def {k n : ℕ} (hk : k ≤ n) (j : Fin k → Fin n) :
    HasCycleS2 hk j = HasCycleS1 hk j :=
  rfl

/-- Characterization of `HasCycleS2`. -/
@[simp, grind =]
lemma hasCycleS2_iff {k n : ℕ} {hk : k ≤ n} {j : Fin k → Fin n} :
    HasCycleS2 hk j ↔ HasCycleS1 hk j :=
  Iff.rfl

/-- General non-abelian variable-elimination lemma for cycle-free multi-shift systems: every
`a i` with `i < k` equals `a j' + (L.map b).sum` for some `j' ≥ k` and nonempty list `L`. -/
theorem prop3_word {G : Type*} [AddGroup G] {n k m : ℕ} (hkn : k < n)
    (a : Fin n → G) (j : Fin k → Fin n) (s : Fin k → Fin m) (b : Fin m → G)
    (hEq : ∀ i : Fin k, a (Fin.castLE hkn.le i) = a (j i) + b (s i))
    (hNoCycle : ¬ HasCycleS2 hkn.le j) :
    ∀ i : Fin k, ∃ j' : Fin n, k ≤ j'.1 ∧ ∃ L : List (Fin m), L ≠ [] ∧
      a (Fin.castLE hkn.le i) = a j' + (L.map b).sum :=
  exists_escape_word hkn a j s b hEq (hasCycleS2_iff.not.mp hNoCycle)

private lemma list_map_sum_eq_sum_count {G : Type*} [AddCommGroup G] {m : ℕ}
    (b : Fin m → G) (L : List (Fin m)) :
    (L.map b).sum = ∑ r : Fin m, L.count r • b r := by
  classical
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hpt : ∀ r : Fin m, (x :: xs).count r • b r =
        (if r = x then b x else 0) + xs.count r • b r := by
      intro r
      by_cases hr : r = x
      · subst hr
        rw [List.count_cons_self, succ_nsmul, add_comm]
        simp
      · rw [List.count_cons_of_ne (Ne.symm hr), ite_eq_right_iff.mpr fun h ↦ (hr h).elim, zero_add]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsingle : (∑ r : Fin m, if r = x then b x else 0) = b x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim
    rw [hsingle]

/-- Commutative specialization of `prop3_word`: in an `[AddCommGroup G]`, every `a i` with
`i < k` equals `a j' + ∑ r, p r • b r` for some `j' ≥ k` and `p` with `∃ r, 0 < p r`. -/
theorem prop3_comm {G : Type*} [AddCommGroup G] {n k m : ℕ} (hkn : k < n)
    (a : Fin n → G) (j : Fin k → Fin n) (s : Fin k → Fin m) (b : Fin m → G)
    (hEq : ∀ i : Fin k, a (Fin.castLE hkn.le i) = a (j i) + b (s i))
    (hNoCycle : ¬ HasCycleS2 hkn.le j) :
    ∀ i : Fin k, ∃ j' : Fin n, k ≤ j'.1 ∧ ∃ p : Fin m → ℕ, (∃ r, 0 < p r) ∧
      a (Fin.castLE hkn.le i) = a j' + ∑ r, p r • b r := by
  intro i
  obtain ⟨j', hj', L, hLne, hsum⟩ := prop3_word hkn a j s b hEq hNoCycle i
  refine ⟨j', hj', fun r ↦ L.count r, ?_, ?_⟩
  · cases L with
    | nil => exact (hLne rfl).elim
    | cons x xs => exact ⟨x, List.count_pos_iff.mpr List.mem_cons_self⟩
  · rwa [← list_map_sum_eq_sum_count]

/-- Inconsistency of the multi-shift mixed equality-dominance system in arbitrary (possibly
non-abelian) additive groups under (P1), (P3), and (P4). -/
theorem prop_revision_1 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hIso : IsIsotone R) (hP4 : IsPropP4 R B) {n k m : ℕ} (hkn : k < n)
    (a : Fin n → G) (j : Fin k → Fin n) (s : Fin k → Fin m)
    (i : {x : Fin n // k ≤ x.1} → Fin k) (b : Fin m → G)
    (hb : ∀ r, b r ∈ B) (hEq : ∀ t : Fin k, a (Fin.castLE hkn.le t) = a (j t) + b (s t))
    (hRel : ∀ x : {x : Fin n // k ≤ x.1}, StrictPart R (a (Fin.castLE hkn.le (i x))) (a x.1))
    (hbI : ∀ r, incomp R (b r) 0) : False := by
  classical
  by_cases hCyc : HasCycleS2 hkn.le j
  · exact false_of_hasCycleS1 hRefl hP4 hkn.le a j s b hb hEq hbI (hasCycleS2_iff.mp hCyc)
  · have hElim := prop3_word hkn a j s b hEq hCyc
    let ι := {x : Fin n // k ≤ x.1}
    have : Nonempty ι := ⟨⟨⟨k, hkn⟩, le_rfl⟩⟩
    choose f hf L hLne hLeq using fun x : ι ↦ hElim (i x)
    let f' : ι → ι := fun x ↦ ⟨f x, hf x⟩
    have hRel' : ∀ x : ι, StrictPart R (a (f' x).1 + ((L x).map b).sum) (a x.1) := by
      intro x
      rw [← hLeq x]
      exact hRel x
    refine false_of_strictPart_add_list hTrans hIso hP4 (fun x : ι ↦ a x.1) f'
      (fun x ↦ (L x).map b) ?_ ?_ ?_ hRel'
    · intro x
      exact List.ne_nil_of_length_pos (by simp [List.length_pos_of_ne_nil (hLne x)])
    · intro x g hg
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
      exact hb r
    · intro x g hg
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
      exact hbI r

/-- Inconsistency of the multi-shift equality-cycle system under reflexivity and (P4). -/
theorem prop_revision_2 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hRefl : ∀ x, R x x) (hP4 : IsPropP4 R B)
    {n m : ℕ} (a : Fin (n + 1) → G) (j : Fin (n + 1) → Fin (n + 1))
    (s : Fin (n + 1) → Fin m) (b : Fin m → G)
    (hb : ∀ r, b r ∈ B) (hEq : ∀ i, a i = a (j i) + b (s i))
    (hbI : ∀ r, incomp R (b r) 0) : False :=
  false_of_cycle_add_eq hRefl hP4 a j (fun i ↦ b (s i)) (fun i ↦ hb (s i))
    (fun i ↦ hbI (s i)) hEq

/-- For a finite nonempty set `A` and a finite multi-shift set `B = Set.range b` (`m + 2` shifts)
all incomparable to `0`, under (P1), (P3), and (P4) on `B`,
`efficientSet R (A + Set.range b) ≠ efficientSet R A`. -/
theorem thm6 {G : Type*} [AddGroup G] {R : G → G → Prop} {A : Set G} {m : ℕ}
    (b : Fin (m + 2) → G) (hRefl : ∀ x, R x x)
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (hP4 : IsPropP4 R (Set.range b)) (hAfin : A.Finite) (hAne : A.Nonempty)
    (hbI : ∀ l, incomp R (b l) 0) :
    efficientSet R (A + Set.range b) ≠ efficientSet R A := by
  classical
  intro hEq
  have hEffSub : efficientSet R A ⊆ A + Set.range b :=
    hEq ▸ efficientSet_subset R (A + Set.range b)
  by_cases hDne : (A \ efficientSet R A).Nonempty
  · have hEne : (efficientSet R A).Nonempty := thm4_nonempty hRefl hTrans hAfin hAne
    obtain ⟨n, k, hkn, a, haE, haD, haSurj⟩ :=
      exists_fin_partition_of_finite hAfin (efficientSet_subset R A) hEne hDne
    have hStepEq : ∀ t : Fin k,
        ∃ j : Fin n, ∃ s : Fin (m + 2), a (Fin.castLE hkn.le t) = a j + b s := by
      intro t
      obtain ⟨x, hxA, y, hyB, hxy⟩ := Set.mem_add.mp (hEffSub (haE t))
      obtain ⟨r, rfl⟩ := hyB
      obtain ⟨idx, hidx⟩ := haSurj x hxA
      exact ⟨idx, r, by rw [← hxy, hidx]⟩
    choose j s hjs using hStepEq
    choose i hi using step_rel_of_partition hRefl hTrans hAfin hkn a haD haSurj
    exact prop_revision_1 hRefl hTrans hIso hP4 hkn a j s i b (fun r ↦ ⟨r, rfl⟩) hjs hi hbI
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hDne
    obtain ⟨n, a, haA, haSurj⟩ := enum_stable_set hAfin hAne
    have hStepEq : ∀ idx : Fin (n + 1),
        ∃ j : Fin (n + 1), ∃ s : Fin (m + 2), a idx = a j + b s := by
      intro idx
      obtain ⟨x, hxA, y, hyB, hxy⟩ := Set.mem_add.mp (hEffSub (hDne (haA idx)))
      obtain ⟨r, rfl⟩ := hyB
      obtain ⟨jdx, hjdx⟩ := haSurj x hxA
      exact ⟨jdx, r, by rw [← hxy, hjdx]⟩
    choose j s hjs using hStepEq
    exact prop_revision_2 hRefl hP4 a j s b (fun r ↦ ⟨r, rfl⟩) hjs hbI

end MultiIncompShift

/-! ### Incomparable shifts alongside `0_G`: `prop4`, `prop4_gen`, `thm7`, and `thm8` -/

section ZeroAndIncompShifts

private lemma false_of_cycle_rel_add {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (hP5 : IsPropP5 R B) {n : ℕ} (a : Fin (n + 1) → G) (i : Fin (n + 1) → Fin (n + 1))
    {b : G} (hb : b ∈ B) (hRel : ∀ j, R (a (i j)) (a j + b))
    (hbI : ¬ R 0 b) : False := by
  have hIter : ∀ (t : ℕ), 0 < t → ∀ j : Fin (n + 1), R (a (i^[t] j)) (a j + t • b) := by
    intro t ht
    induction t with
    | zero => exact (Nat.not_lt_zero 0 ht).elim
    | succ t ih =>
      intro j
      cases t with
      | zero => simpa [one_nsmul] using hRel j
      | succ t' =>
        have h1 : R (a (i^[t' + 1] j)) (a j + (t' + 1) • b) := ih (Nat.succ_pos t') j
        have h2 : R (a (i (i^[t' + 1] j))) (a (i^[t' + 1] j) + b) := hRel (i^[t' + 1] j)
        have h1' : R (a (i^[t' + 1] j) + b) ((a j + (t' + 1) • b) + b) := hIso.add_right b h1
        rw [add_assoc, ← succ_nsmul] at h1'
        rw [Function.iterate_succ_apply']
        exact hTrans _ _ _ h2 h1'
  obtain ⟨x, p, hpPos, hx⟩ := exists_iterate_cycle i
  have hCyc : R (a x) (a x + p • b) := by
    have h := hIter p hpPos x
    rwa [hx] at h
  have h0pb : R 0 (p • b) := by
    simpa [neg_add_cancel_left] using hIso.add_left (-a x) hCyc
  exact hbI (hP5.toP5' p hpPos b hb h0pb)

/-- Inconsistency of the single-shift strict-dominance system under (P1), (P3), and (P5). -/
theorem prop4 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (hP5 : IsPropP5 R B) {n : ℕ} (a : Fin (n + 1) → G) (i : Fin (n + 1) → Fin (n + 1))
    {b : G} (hb : b ∈ B) (hRel : ∀ j, StrictPart R (a (i j)) (a j + b))
    (hbI : incomp R b 0) : False :=
  false_of_cycle_rel_add hTrans hIso hP5 a i hb (fun j ↦ (hRel j).1) hbI.2

/-- Inconsistency of the multi-shift strict-dominance system under (P1), (P3), and (P5). -/
theorem prop4_gen {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (hP5 : IsPropP5 R B) {n m : ℕ} (a : Fin (n + 1) → G)
    (i : Fin (n + 1) → Fin (m + 1) → Fin (n + 1)) (b : Fin (m + 1) → G)
    (hb : ∀ l, b l ∈ B) (hRel : ∀ j l, StrictPart R (a (i j l)) (a j + b l))
    (hbI : ∀ l, incomp R (b l) 0) : False :=
  prop4 hTrans hIso hP5 a (fun j ↦ i j 0) (hb 0) (fun j ↦ hRel j 0) (hbI 0)

private lemma ne_efficientSet_of_mem_incomp {G : Type*} [AddGroup G] {R : G → G → Prop}
    {A B : Set G} (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hIso : IsIsotone R) (hP5 : IsPropP5 R B) (hAfin : A.Finite) (hAne : A.Nonempty)
    (hBfin : B.Finite) {b₀ : G} (hb₀B : b₀ ∈ B) (hb₀I : incomp R b₀ 0) :
    efficientSet R (A + B) ≠ efficientSet R A := by
  classical
  intro hEq
  have hABfin : (A + B).Finite := hAfin.add hBfin
  obtain ⟨n, a, haA, haSurj⟩ := enum_stable_set hAfin hAne
  have hDom : ∀ j : Fin (n + 1), ∃ i : Fin (n + 1), R (a i) (a j + b₀) := by
    intro j
    have hmem : a j + b₀ ∈ A + B := Set.add_mem_add (haA j) hb₀B
    obtain ⟨e, heEff, heRel, _⟩ := thm4_exists_efficient hRefl hTrans hABfin (a j + b₀) hmem
    have heA : e ∈ A := efficientSet_subset R A (hEq ▸ heEff)
    obtain ⟨idx, hidx⟩ := haSurj e heA
    exact ⟨idx, hidx.symm ▸ heRel⟩
  choose i hi using hDom
  exact false_of_cycle_rel_add hTrans hIso hP5 a i hb₀B hi hb₀I.2

/-- For a finite nonempty set `A` and `B = {0, b}` with `incomp R b 0`, under reflexivity, (P1),
(P3), and (P5) on `{0, b}`, `efficientSet R (A + {0, b}) ≠ efficientSet R A`. This strictly
generalizes the stable case since `efficientSet R (A + B) = efficientSet R A ⊆ A` together with
`thm4` already forces a domination cycle inside `A` without requiring `IsStable R A`. -/
theorem thm7 {G : Type*} [AddGroup G] {R : G → G → Prop} {A : Set G} {b : G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hIso : IsIsotone R) (hP5 : IsPropP5 R {0, b})
    (hAfin : A.Finite) (hAne : A.Nonempty) (hbI : incomp R b 0) :
    efficientSet R (A + {0, b}) ≠ efficientSet R A :=
  ne_efficientSet_of_mem_incomp hRefl hTrans hIso hP5 hAfin hAne
    ((Set.finite_singleton b).insert 0) (by simp) hbI

/-- For a finite nonempty set `A` and `B = insert 0 (Set.range b)` (`m + 2` nonzero shifts all
incomparable to `0`), under reflexivity, (P1), (P3), and (P5) on `B`,
`efficientSet R (A + insert 0 (Set.range b)) ≠ efficientSet R A`. As in `thm7`, `IsStable R A`
is not required. -/
theorem thm8 {G : Type*} [AddGroup G] {R : G → G → Prop} {A : Set G} {m : ℕ}
    (b : Fin (m + 2) → G) (hRefl : ∀ x, R x x)
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (hP5 : IsPropP5 R (insert 0 (Set.range b)))
    (hAfin : A.Finite) (hAne : A.Nonempty) (hbI : ∀ l, incomp R (b l) 0) :
    efficientSet R (A + insert 0 (Set.range b)) ≠ efficientSet R A :=
  ne_efficientSet_of_mem_incomp hRefl hTrans hIso hP5 hAfin hAne
    ((Set.finite_range b).insert 0) (Set.mem_insert_of_mem 0 ⟨0, rfl⟩) (hbI 0)

end ZeroAndIncompShifts

end Papers.arxiv_2412_16331
