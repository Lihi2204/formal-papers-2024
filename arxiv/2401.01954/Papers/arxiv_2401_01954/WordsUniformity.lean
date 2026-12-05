module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.Words

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort

/-!
# Uniformity Padding, Endpoint Shifts, and Existence of $k$-Uniform Words

This module proves the Kitaev–Pyatkin (2008) uniform word-representability theorems used in
Section 2 of Tithi Dwary and K. V. Krishna, *Word-Representability of Graphs with respect to Split
Recomposition* (`arXiv:2401.01954v1`): cyclic positioning of any chosen vertex at the start or end
of a $k$-uniform representing word, upward monotonicity ($k$-word-representability implies
$t$-word-representability for all $t \ge k$), and existence of a $k$-uniform representing word for
every word-representable finite simple graph.

## Main declarations

- `Papers.arxiv_2401_01954.IsKWordRepresentable.exists_endsWith`,
  `Papers.arxiv_2401_01954.IsKWordRepresentable.exists_startsWith`: positioning a chosen vertex
  at the end or start of a $k$-uniform representing word.
- `Papers.arxiv_2401_01954.IsKWordRepresentable.of_le`: Kitaev–Pyatkin (2008), Observation 4
  ($k$-word-representability implies $t$-word-representability for all $t \ge k$).
- `Papers.arxiv_2401_01954.IsWordRepresentable.exists_isKWordRepresentable`: Kitaev–Pyatkin
  (2008), Theorem 3 (every word-representable finite simple graph is $k$-word-representable for
  some $k \ge 1$).

## Source correspondence

- Section 2 (`paper.tex`, lines 85–88): cited properties from
  Kitaev–Pyatkin (2008).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section UniformExistence

variable {V : Type*}

/-- Every $k$-word-representable graph has a $k$-uniform representing word ending with any chosen
vertex $m$. -/
theorem IsKWordRepresentable.exists_endsWith {G : SimpleGraph V} {k : ℕ}
    (hG : IsKWordRepresentable G k) (m : V) :
    ∃ w : List V, IsKUniform w k ∧ IsWordRepresentedBy G w ∧ ∃ w₀ : List V, w = w₀ ++ [m] := by
  obtain ⟨hk, w, hunif, hmem, halt⟩ := hG
  obtain ⟨x, y, rfl⟩ := List.append_of_mem (hunif.mem hk m)
  let w' : List V := y ++ x ++ [m]
  have hrot : x ++ m :: y = (x ++ [m]) ++ y := by simp
  have hunif' : IsKUniform w' k := by
    classical
    rw [isKUniform_iff] at hunif ⊢
    intro z
    have hz := hunif z
    simp only [List.count_append, List.count_cons] at hz
    simp only [w', List.count_append, List.count_cons, List.count_nil]
    omega
  refine ⟨w', hunif', ⟨fun z ↦ ?_, fun a b hab ↦ ?_⟩, y ++ x, rfl⟩
  · have hz : z ∈ x ++ m :: y := hmem z
    change z ∈ y ++ x ++ [m]
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  · rw [halt a b hab]
    have h1 : Alternates ((x ++ [m]) ++ y) a b ↔ Alternates (y ++ (x ++ [m])) a b :=
      (hrot ▸ hunif).alternates_append_rotate.symm
    simpa [w', List.append_assoc] using h1

/-- Every $k$-word-representable graph has a $k$-uniform representing word starting with any chosen
vertex $m$. -/
theorem IsKWordRepresentable.exists_startsWith {G : SimpleGraph V} {k : ℕ}
    (hG : IsKWordRepresentable G k) (m : V) :
    ∃ w : List V, IsKUniform w k ∧ IsWordRepresentedBy G w ∧ ∃ w₀ : List V, w = m :: w₀ := by
  obtain ⟨hk, w, hunif, hmem, halt⟩ := hG
  obtain ⟨x, y, rfl⟩ := List.append_of_mem (hunif.mem hk m)
  let w' : List V := m :: (y ++ x)
  have hunif' : IsKUniform w' k := by
    classical
    rw [isKUniform_iff] at hunif ⊢
    intro z
    have hz := hunif z
    simp only [List.count_append, List.count_cons] at hz
    simp only [w', List.count_append, List.count_cons]
    omega
  refine ⟨w', hunif', ⟨fun z ↦ ?_, fun a b hab ↦ ?_⟩, y ++ x, rfl⟩
  · have hz : z ∈ x ++ m :: y := hmem z
    change z ∈ m :: (y ++ x)
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  · rw [halt a b hab]
    have h1 := hunif.alternates_append_rotate (a := a) (b := b)
    simpa [w', List.append_assoc] using h1.symm

private def firstOccAux [DecidableEq V] (seen : Finset V) : List V → List V
  | [] => []
  | x :: xs => if x ∈ seen then firstOccAux seen xs else x :: firstOccAux (insert x seen) xs

private lemma mem_firstOccAux_iff [DecidableEq V] (seen : Finset V) (w : List V) (x : V) :
    x ∈ firstOccAux seen w ↔ x ∈ w ∧ x ∉ seen := by
  induction w generalizing seen with
  | nil => simp [firstOccAux]
  | cons y ys ih =>
    simp only [firstOccAux]
    by_cases hy : y ∈ seen
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ih]
      simp only [List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (by rintro rfl; exact h2 hy), h2⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      simp only [List.mem_cons, ih, Finset.mem_insert, not_or]
      constructor
      · rintro (rfl | ⟨h1, _, h2⟩)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨h1, hxy, h2⟩

private lemma nodup_firstOccAux [DecidableEq V] (seen : Finset V) (w : List V) :
    (firstOccAux seen w).Nodup := by
  induction w generalizing seen with
  | nil => simp [firstOccAux]
  | cons y ys ih =>
    simp only [firstOccAux]
    by_cases hy : y ∈ seen
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
      exact ih seen
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), List.nodup_cons]
      refine ⟨fun hm ↦ ?_, ih (insert y seen)⟩
      have h2 := ((mem_firstOccAux_iff (insert y seen) ys y).mp hm).2
      simp at h2

private lemma count_firstOccAux [DecidableEq V] (seen : Finset V) (w : List V) (x : V) :
    (firstOccAux seen w).count x = if x ∈ w ∧ x ∉ seen then 1 else 0 := by
  by_cases hx : x ∈ w ∧ x ∉ seen
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    exact List.count_eq_one_of_mem
      (nodup_firstOccAux seen w) ((mem_firstOccAux_iff seen w x).mpr hx)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), List.count_eq_zero]
    intro hm
    exact hx ((mem_firstOccAux_iff seen w x).mp hm)

private lemma subword_firstOccAux_pair [DecidableEq V] {a b : V} (hab : a ≠ b) (seen : Finset V)
    (ha_seen : a ∉ seen) (hb_seen : b ∉ seen) (w : List V) (ha : a ∈ w) (hb : b ∈ w) :
    subword (firstOccAux seen w) {a, b} =
      if (subword w {a, b}).head? = some a then [a, b] else [b, a] := by
  induction w generalizing seen with
  | nil => simp at ha
  | cons y ys ih =>
    simp only [firstOccAux]
    by_cases hya : y = a
    · subst hya
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_seen),
        subword_cons_of_mem _ (by simp), subword_cons_of_mem _ (by simp)]
      have hb_ys : b ∈ ys := (List.mem_cons.mp hb).resolve_left hab.symm
      have hb_not : b ∉ insert y seen := by simp [hb_seen, hab.symm]
      have hcount_a : (subword (firstOccAux (insert y seen) ys) {y, b}).count y = 0 := by
        rw [count_subword_of_mem _ (by simp), count_firstOccAux]
        simp
      have hcount_b : (subword (firstOccAux (insert y seen) ys) {y, b}).count b = 1 := by
        rw [count_subword_of_mem _ (by simp), count_firstOccAux]
        simp [hb_ys, hb_not]
      have hlen : (subword (firstOccAux (insert y seen) ys) {y, b}).length = 1 := by
        rw [length_two_letter_eq_add_count hab _ (fun z hz ↦ (mem_subword_iff.mp hz).2),
          hcount_a, hcount_b]
      cases hlist : subword (firstOccAux (insert y seen) ys) {y, b} with
      | nil => simp [hlist] at hlen
      | cons z zs =>
        simp only [hlist, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
        subst zs
        have hzb : z = b := by
          have hm_in : z ∈ subword (firstOccAux (insert y seen) ys) {y, b} := by
            rw [hlist]
            exact List.mem_singleton.mpr rfl
          rcases (mem_subword_iff.mp hm_in).2 with rfl | rfl
          · exfalso
            have hm1 := (mem_subword_iff.mp hm_in).1
            rw [mem_firstOccAux_iff] at hm1
            simp at hm1
          · rfl
        subst hzb
        simp
    · by_cases hyb : y = b
      · subst hyb
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb_seen),
          subword_cons_of_mem _ (by simp), subword_cons_of_mem _ (by simp)]
        have ha_ys : a ∈ ys := (List.mem_cons.mp ha).resolve_left hab
        have ha_not : a ∉ insert y seen := by simp [ha_seen, hab]
        have hcount_a : (subword (firstOccAux (insert y seen) ys) {a, y}).count a = 1 := by
          rw [count_subword_of_mem _ (by simp), count_firstOccAux]
          simp [ha_ys, ha_not]
        have hcount_b : (subword (firstOccAux (insert y seen) ys) {a, y}).count y = 0 := by
          rw [count_subword_of_mem _ (by simp), count_firstOccAux]
          simp
        have hlen : (subword (firstOccAux (insert y seen) ys) {a, y}).length = 1 := by
          rw [length_two_letter_eq_add_count hab _ (fun z hz ↦ (mem_subword_iff.mp hz).2),
            hcount_a, hcount_b]
        cases hlist : subword (firstOccAux (insert y seen) ys) {a, y} with
        | nil => simp [hlist] at hlen
        | cons z zs =>
          simp only [hlist, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
          subst zs
          have hza : z = a := by
            have hm_in : z ∈ subword (firstOccAux (insert y seen) ys) {a, y} := by
              rw [hlist]
              exact List.mem_singleton.mpr rfl
            rcases (mem_subword_iff.mp hm_in).2 with rfl | rfl
            · rfl
            · exfalso
              have hm1 := (mem_subword_iff.mp hm_in).1
              rw [mem_firstOccAux_iff] at hm1
              simp at hm1
          subst hza
          simp; tauto
      · have hy_not : y ∉ ({a, b} : Set V) := by simp [hya, hyb]
        have ha_ys : a ∈ ys := (List.mem_cons.mp ha).resolve_left (Ne.symm hya)
        have hb_ys : b ∈ ys := (List.mem_cons.mp hb).resolve_left (Ne.symm hyb)
        by_cases hy : y ∈ seen
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), subword_cons_of_notMem _ hy_not]
          exact ih seen ha_seen hb_seen ha_ys hb_ys
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
            subword_cons_of_notMem _ hy_not, subword_cons_of_notMem _ hy_not]
          exact ih (insert y seen) (by simp [Ne.symm hya, ha_seen])
            (by simp [Ne.symm hyb, hb_seen]) ha_ys hb_ys

private lemma chain_append_pair_of_head [DecidableEq V] {a b : V} (hab : a ≠ b) :
    ∀ (l : List V),
      (∀ x ∈ l, x = a ∨ x = b) →
      (∃ m : ℕ, l.length = 2 * m) →
      l.IsChain (· ≠ ·) →
      (l ++ if l.head? = some a then [a, b] else [b, a]).IsChain (· ≠ ·)
  | [], _, _, _ => by simp [hab.symm]
  | [_], _, ⟨m, hm⟩, _ => by simp at hm; omega
  | [x, y], hmem, _, hchain => by
    have hxy : x ≠ y := (List.isChain_cons_cons.mp hchain).1
    rcases hmem x (by simp) with rfl | rfl <;> rcases hmem y (by simp) with rfl | rfl
    · exact absurd rfl hxy
    · simp [hab, hab.symm]
    · simp [hab, hab.symm]
    · exact absurd rfl hxy
  | x :: y :: z :: ws, hmem, ⟨m, hm⟩, hchain => by
    have hxy : x ≠ y := (List.isChain_cons_cons.mp hchain).1
    have hchain1 : (y :: z :: ws).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
    have hyz : y ≠ z := (List.isChain_cons_cons.mp hchain1).1
    have hchain2 : (z :: ws).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain1).2
    have hzx : z = x := by
      rcases hmem x (by simp) with rfl | rfl <;>
        rcases hmem y (by simp) with rfl | rfl <;>
        rcases hmem z (by simp) with rfl | rfl <;>
        first | rfl | exact absurd rfl hxy | exact absurd rfl hyz
    have hlen' : ∃ m' : ℕ, (z :: ws).length = 2 * m' := by
      cases m with
      | zero => simp at hm
      | succ m' =>
        refine ⟨m', ?_⟩
        simp only [List.length_cons, Nat.mul_add] at hm ⊢
        omega
    have ih := chain_append_pair_of_head hab (z :: ws)
      (fun u hu ↦ hmem u (by simp [hu])) hlen' hchain2
    simp only [List.head?_cons, hzx, List.cons_append] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hzx ▸ hyz, ih⟩⟩

/-- **Kitaev–Pyatkin (2008), Observation 4**: every $k$-word-representable graph is also
$t$-word-representable for all $t \ge k$. -/
theorem IsKWordRepresentable.of_le {G : SimpleGraph V} {k t : ℕ}
    (hG : IsKWordRepresentable G k) (hkt : k ≤ t) : IsKWordRepresentable G t := by
  classical
  induction t, hkt using Nat.le_induction with
  | base => exact hG
  | succ t _ ih =>
    obtain ⟨ht1, w, hunif, hmem, halt⟩ := ih
    let p : List V := firstOccAux ∅ w
    have hp_unif : IsKUniform p 1 := by
      rw [isKUniform_iff]
      intro v
      simp [p, count_firstOccAux, hmem v]
    refine ⟨by omega, w ++ p, hunif.append hp_unif,
      fun v ↦ List.mem_append.mpr (Or.inl (hmem v)), ?_⟩
    intro a b hab
    rw [halt a b hab]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine ⟨hab, List.mem_append.mpr (Or.inl (hmem a)),
        List.mem_append.mpr (Or.inl (hmem b)), ?_⟩
      rw [subword_append,
        subword_firstOccAux_pair hab ∅ (by simp) (by simp) w (hmem a) (hmem b)]
      have heven : ∃ m : ℕ, (subword w {a, b}).length = 2 * m :=
        ⟨_, subword_pair_length_of_isKUniform hunif hab⟩
      exact chain_append_pair_of_head hab (subword w {a, b})
        (fun x hx ↦ (mem_subword_iff.mp hx).2) heven h.isChain
    · refine ⟨hab, hmem a, hmem b, ?_⟩
      have hpre : subword w {a, b} <+: subword (w ++ p) {a, b} := by
        rw [subword_append]
        exact List.prefix_append _ _
      exact h.isChain.prefix hpre

private lemma isChain_append_singleton_of_getLast?_ne {a b : V} (hab : a ≠ b) :
    ∀ (l : List V), (∀ x ∈ l, x = a ∨ x = b) → l.IsChain (· ≠ ·) →
      l.getLast? ≠ some a → (l ++ [a]).IsChain (· ≠ ·)
  | [], _, _, _ => by simp
  | [x], hmem, _, hlast => by
    rcases hmem x (by simp) with rfl | rfl
    · simp at hlast
    · simp [hab.symm]
  | x :: y :: zs, hmem, hchain, hlast => by
    have hxy : x ≠ y := (List.isChain_cons_cons.mp hchain).1
    have hchain' : (y :: zs).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
    rw [List.getLast?_cons_cons] at hlast
    have ih := isChain_append_singleton_of_getLast?_ne hab (y :: zs)
      (fun u hu ↦ hmem u (by simp [hu])) hchain' hlast
    simp only [List.cons_append] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨hxy, ih⟩

private lemma getLast?_eq_or_eq_of_mem_pair {a b : V} :
    ∀ (l : List V), (∀ x ∈ l, x = a ∨ x = b) → l ≠ [] →
      l.getLast? = some a ∨ l.getLast? = some b
  | [], _, hne => absurd rfl hne
  | [x], hmem, _ => (hmem x (by simp)).imp (by simp) (by simp)
  | _ :: y :: zs, hmem, _ => by
    rw [List.getLast?_cons_cons]
    exact getLast?_eq_or_eq_of_mem_pair (y :: zs) (fun u hu ↦ hmem u (by simp [hu])) (by simp)

private lemma chain_two_letters_balance [DecidableEq V] :
    ∀ (l : List V) {a b : V}, a ≠ b → (∀ x ∈ l, x = a ∨ x = b) → l.IsChain (· ≠ ·) →
      l.head? = some a →
      l.count b + (if l.getLast? = some a then 1 else 0) = l.count a
  | [], _, _, _, _, _, hhead => by simp at hhead
  | [x], a, b, hab, _, _, hhead => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp [hab]
  | x :: y :: zs, a, b, hab, hmem, hchain, hhead => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hxy : x ≠ y := (List.isChain_cons_cons.mp hchain).1
    have hchain' : (y :: zs).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
    have hyb : y = b := (hmem y (by simp)).resolve_left hxy.symm
    subst hyb
    have ih := chain_two_letters_balance (y :: zs) hab.symm
      (fun u hu ↦ (hmem u (by simp [hu])).symm) hchain' rfl
    have hlast_cases := getLast?_eq_or_eq_of_mem_pair (y :: zs)
      (fun u hu ↦ hmem u (by simp [hu])) (by simp)
    rw [List.getLast?_cons_cons]
    rcases hlast_cases with h1 | h2
    · rw [h1] at ih ⊢
      simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
        Option.some.injEq, hab, ↓reduceIte] at ih ⊢
      omega
    · rw [h2] at ih ⊢
      simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
        Option.some.injEq, hab, hab.symm, ↓reduceIte] at ih ⊢
      omega

private lemma chain_two_letters_count_le_of_getLast?_eq [DecidableEq V] {a b : V} (hab : a ≠ b)
    (l : List V) (hmem : ∀ x ∈ l, x = a ∨ x = b) (hchain : l.IsChain (· ≠ ·))
    (hlast : l.getLast? = some a) : l.count b ≤ l.count a := by
  cases l with
  | nil => simp at hlast
  | cons x xs =>
    rcases hmem x (by simp) with rfl | rfl
    · have hbal := chain_two_letters_balance (x :: xs) hab hmem hchain rfl
      rw [hlast] at hbal
      simp only [↓reduceIte] at hbal
      omega
    · have hbal := chain_two_letters_balance (x :: xs) hab.symm
        (fun u hu ↦ (hmem u hu).symm) hchain rfl
      rw [hlast] at hbal
      simp only [Option.some.injEq, hab, ↓reduceIte] at hbal
      omega

private def lastOccIdx [DecidableEq V] (v : V) : List V → ℕ
  | [] => 0
  | _ :: xs => if v ∈ xs then lastOccIdx v xs + 1 else 0

private lemma lastOccIdx_inj [DecidableEq V] {a b : V} :
    ∀ (w : List V), a ∈ w → b ∈ w → lastOccIdx a w = lastOccIdx b w → a = b
  | [], ha, _, _ => by simp at ha
  | _ :: xs, ha, hb, heq => by
    simp only [lastOccIdx] at heq
    by_cases ha_xs : a ∈ xs <;> by_cases hb_xs : b ∈ xs
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_xs h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hb_xs h)] at heq
      exact lastOccIdx_inj xs ha_xs hb_xs (by omega)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_xs h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb_xs)] at heq
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_xs),
        ite_eq_left_iff.mpr (fun h ↦ absurd hb_xs h)] at heq
      omega
    · exact ((List.mem_cons.mp ha).resolve_right ha_xs).trans
        ((List.mem_cons.mp hb).resolve_right hb_xs).symm

private lemma getLast?_eq_some_of_forall_eq {a : V} :
    ∀ (l : List V), (∀ u ∈ l, u = a) → a ∈ l → l.getLast? = some a
  | [], _, hm => by simp at hm
  | [u], hall, _ => by simp [hall u (by simp)]
  | _ :: v :: ws, hall, _ => by
    rw [List.getLast?_cons_cons]
    exact getLast?_eq_some_of_forall_eq (v :: ws) (fun u hu ↦ hall u (by simp [hu]))
      (by rw [hall v (by simp)]; simp)

private lemma subword_getLast?_eq_of_lastOccIdx_lt [DecidableEq V] {a b : V} (hab : a ≠ b) :
    ∀ (w : List V), a ∈ w → b ∈ w → lastOccIdx b w < lastOccIdx a w →
      (subword w {a, b}).getLast? = some a
  | [], ha, _, _ => by simp at ha
  | x :: xs, ha, hb, hlt => by
    simp only [lastOccIdx] at hlt
    by_cases ha_xs : a ∈ xs
    · have hxs_last : (subword xs {a, b}).getLast? = some a := by
        by_cases hb_xs : b ∈ xs
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_xs h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hb_xs h)] at hlt
          exact subword_getLast?_eq_of_lastOccIdx_lt hab xs ha_xs hb_xs (by omega)
        · have hall_a : ∀ u ∈ subword xs {a, b}, u = a := by
            intro u hu
            obtain ⟨hu1, hu2⟩ := mem_subword_iff.mp hu
            rcases hu2 with rfl | rfl
            · rfl
            · exact absurd hu1 hb_xs
          exact getLast?_eq_some_of_forall_eq (subword xs {a, b}) hall_a
            (mem_subword_iff.mpr ⟨ha_xs, by simp⟩)
      by_cases hx : x ∈ ({a, b} : Set V)
      · rw [subword_cons_of_mem _ hx]
        cases hsub : subword xs {a, b} with
        | nil => simp [hsub] at hxs_last
        | cons z zs =>
          rw [hsub] at hxs_last
          simpa using hxs_last
      · rw [subword_cons_of_notMem _ hx]
        exact hxs_last
    · have hxa : x = a := ((List.mem_cons.mp ha).resolve_right ha_xs).symm
      subst hxa
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_xs)] at hlt
      exact absurd hlt (Nat.not_lt_zero _)

/-- **Kitaev–Pyatkin (2008), Theorem 3**: every word-representable finite simple graph is
$k$-word-representable for some $k \ge 1$. -/
theorem IsWordRepresentable.exists_isKWordRepresentable [Finite V] {G : SimpleGraph V}
    (hG : IsWordRepresentable G) : ∃ k : ℕ, IsKWordRepresentable G k := by
  classical
  cases nonempty_fintype V
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · refine ⟨1, le_rfl, [], ?_, fun v ↦ isEmptyElim v, fun a ↦ isEmptyElim a⟩
    rw [isKUniform_iff]
    intro v
    exact isEmptyElim v
  · obtain ⟨w₀, hmem₀, halt₀⟩ := hG
    let k : ℕ := Finset.univ.sup (fun v : V ↦ w₀.count v)
    have hk_pos : 1 ≤ k := by
      have hc : 1 ≤ w₀.count v₀ := List.count_pos_iff.mpr (hmem₀ v₀)
      have hle : w₀.count v₀ ≤ k :=
        Finset.le_sup (f := fun v : V ↦ w₀.count v) (Finset.mem_univ v₀)
      omega
    have hk_bound₀ : ∀ v : V, w₀.count v ≤ k := fun v ↦
      Finset.le_sup (f := fun x : V ↦ w₀.count x) (Finset.mem_univ v)
    suffices hstep : ∀ (d : ℕ) (w : List V),
        IsWordRepresentedBy G w → (∀ v : V, w.count v ≤ k) →
        Finset.sum Finset.univ (fun v : V ↦ k - w.count v) = d →
        ∃ w' : List V, IsKUniform w' k ∧ IsWordRepresentedBy G w' by
      obtain ⟨w', hunif', hrep'⟩ :=
        hstep (Finset.sum Finset.univ (fun v : V ↦ k - w₀.count v)) w₀ ⟨hmem₀, halt₀⟩ hk_bound₀ rfl
      exact ⟨k, hk_pos, w', hunif', hrep'⟩
    intro d
    induction d with
    | zero =>
      intro w hrep hbound hsum
      refine ⟨w, ?_, hrep⟩
      rw [isKUniform_iff]
      intro v
      have hz : k - w.count v = 0 :=
        Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
      have hle := hbound v
      omega
    | succ d ih =>
      intro w ⟨hmem, halt⟩ hbound hsum
      let M : Finset V := Finset.univ.filter (fun v : V ↦ w.count v < k)
      have hM_ne : M.Nonempty := by
        by_contra hM_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hM_empty
        have hzero : Finset.sum Finset.univ (fun v : V ↦ k - w.count v) = 0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hnot : v ∉ M := by simp [hM_empty]
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          omega
        omega
      let m : ℕ := M.inf' hM_ne (fun v : V ↦ w.count v)
      obtain ⟨y₀, hy₀M, hy₀_eq⟩ := Finset.exists_mem_eq_inf' hM_ne (fun v : V ↦ w.count v)
      let M₀ : Finset V := M.filter (fun v : V ↦ w.count v = m)
      have hM₀_ne : M₀.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀M, hy₀_eq.symm⟩⟩
      obtain ⟨x₀, hx₀M₀, hx₀_min⟩ := Finset.exists_mem_eq_inf' hM₀_ne (fun v : V ↦ lastOccIdx v w)
      have hx₀M : x₀ ∈ M := (Finset.mem_filter.mp hx₀M₀).1
      have hx₀_cnt : w.count x₀ = m := (Finset.mem_filter.mp hx₀M₀).2
      have hx₀_lt : w.count x₀ < k := (Finset.mem_filter.mp hx₀M).2
      let w' : List V := w ++ [x₀]
      have hbound' : ∀ v : V, w'.count v ≤ k := by
        intro v
        by_cases hv : v = x₀
        · subst hv
          simp [w', List.count_append]
          omega
        · simp [w', List.count_append, List.count_cons_of_ne (Ne.symm hv),
            List.count_nil, hbound v]
      have hsum' : Finset.sum Finset.univ (fun v : V ↦ k - w'.count v) = d := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun v : V ↦ k - w.count v)
          (Finset.mem_univ x₀)
        have hsplit' := Finset.add_sum_erase Finset.univ (fun v : V ↦ k - w'.count v)
          (Finset.mem_univ x₀)
        have herase : Finset.sum (Finset.univ.erase x₀) (fun v : V ↦ k - w'.count v) =
            Finset.sum (Finset.univ.erase x₀) (fun v : V ↦ k - w.count v) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvx : v ≠ x₀ := (Finset.mem_erase.mp hv).1
          simp [w', List.count_append, List.count_cons_of_ne (Ne.symm hvx),
            List.count_nil]
        have hx₀_w' : w'.count x₀ = w.count x₀ + 1 := by simp [w', List.count_append]
        omega
      have hrep' : IsWordRepresentedBy G w' := by
        refine ⟨fun v ↦ List.mem_append.mpr (Or.inl (hmem v)), fun a b hab ↦ ?_⟩
        suffices hsym : ∀ {u v : V}, u ≠ v → u = x₀ → (G.Adj u v ↔ Alternates w' u v) by
          by_cases ha : a = x₀
          · exact hsym hab ha
          · by_cases hb : b = x₀
            · rw [adj_comm, alternates_comm]
              exact hsym hab.symm hb
            · have hsub_eq : subword w' {a, b} = subword w {a, b} := by
                have hx₀_not : x₀ ∉ ({a, b} : Set V) := by simp [Ne.symm ha, Ne.symm hb]
                simp [w', subword_append, subword_cons_of_notMem _ hx₀_not]
              rw [halt a b hab, alternates_iff_of_subword_eq hsub_eq]
        intro u v huv hu
        subst u
        rw [halt x₀ v huv]
        refine ⟨fun halt_w ↦ ?_, fun halt_w' ↦ ?_⟩
        · refine ⟨huv, List.mem_append.mpr (Or.inl (hmem x₀)),
            List.mem_append.mpr (Or.inl (hmem v)), ?_⟩
          rw [subword_append, subword_cons_of_mem _ (by simp), subword_nil]
          have hnot_last : (subword w {x₀, v}).getLast? ≠ some x₀ := by
            intro hlast
            have hle_cnt := chain_two_letters_count_le_of_getLast?_eq huv (subword w {x₀, v})
              (fun z hz ↦ (mem_subword_iff.mp hz).2) halt_w.isChain hlast
            rw [count_subword_of_mem _ (by simp), count_subword_of_mem _ (by simp)] at hle_cnt
            have hvM : v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
            have hm_le : m ≤ w.count v := Finset.inf'_le (fun z ↦ w.count z) hvM
            have hvM₀ : v ∈ M₀ := Finset.mem_filter.mpr ⟨hvM, by omega⟩
            have hidx_le := Finset.inf'_le (fun z ↦ lastOccIdx z w) hvM₀
            have hne_idx : lastOccIdx v w ≠ lastOccIdx x₀ w :=
              fun heq ↦ huv.symm (lastOccIdx_inj w (hmem v) (hmem x₀) heq)
            have hidx_lt : lastOccIdx v w < lastOccIdx x₀ w := by
              by_contra hge
              have hlast_v := subword_getLast?_eq_of_lastOccIdx_lt huv.symm w (hmem v) (hmem x₀)
                (by omega)
              rw [Set.pair_comm, hlast] at hlast_v
              exact huv (Option.some.inj hlast_v)
            omega
          exact isChain_append_singleton_of_getLast?_ne huv (subword w {x₀, v})
            (fun z hz ↦ (mem_subword_iff.mp hz).2) halt_w.isChain hnot_last
        · refine ⟨huv, hmem x₀, hmem v, ?_⟩
          have hpre : subword w {x₀, v} <+: subword w' {x₀, v} := by
            rw [subword_append]
            exact List.prefix_append _ _
          exact halt_w'.isChain.prefix hpre
      exact ih w' hrep' hbound' hsum'

end UniformExistence

end Papers.arxiv_2401_01954
