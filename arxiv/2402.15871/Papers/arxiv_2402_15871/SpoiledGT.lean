module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15871.Resolution
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Ring

/-!
# The Tripartite Spoiled Ordering Principle and Its General Resolution Upper Bound

This module defines the explicit family of non-tautological CNF formulas `spoiledGT q` (the
tripartite vertex-disjoint spoiled ordering principle on `27 * q` vertices), verifies its basic
combinatorial properties, and proves that `spoiledGT q` admits a cubic-size general resolution
refutation via Stålmarck's refutation of the ordering principle `GT_n`.

Together with the exponential regular resolution lower bound in
`Papers.arxiv_2402_15871.RegularSeparation`, this establishes an unconditional exponential
separation between general and regular resolution used for Corollary 4.2
(`cor:regular-under-substitutions`) of Sam Buss and Emre Yolcu, "Regular resolution effectively
simulates resolution" (`arXiv:2402.15871`).

## Main definitions

* `Papers.arxiv_2402_15871.spoiledGT`: the spoiled ordering principle CNF family over `ℕ`.

## Main results

* `Papers.arxiv_2402_15871.spoiledGT_not_isTautology`: no clause of `spoiledGT q` is
  tautological.
* `Papers.arxiv_2402_15871.mem_vars_spoiledGT`: every variable of `spoiledGT q` encodes an edge
  `edgeVar q a b` with `a < b < 27 * q`.
* `Papers.arxiv_2402_15871.exists_refutation_spoiledGT`: cubic-size general resolution refutation
  of `spoiledGT q`.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL

/-! ### Tripartite spoiled ordering principle `spoiledGT q` -/

/-- Number of vertices `27 * q` in `spoiledGT q`. -/
@[expose] def gtNumVerts (q : ℕ) : ℕ := 27 * q

/-- Class size `9 * q` in the 3-partite vertex set of `spoiledGT q`. -/
@[expose] def gtClassSize (q : ℕ) : ℕ := 9 * q

/-- Vertex constructor `(c, i) ↦ c * (9 * q) + i` for `c < 3`, `i < 9 * q`. -/
@[expose] def gtVert (q c i : ℕ) : ℕ := c * gtClassSize q + i

/-- Variable encoding an unordered pair `{u, v}` via `u * (27 * q) + v` (for `u < v < 27 * q`). -/
@[expose] def edgeVar (q u v : ℕ) : ℕ := u * gtNumVerts q + v

/-- Source endpoint `x / (27 * q)` of an encoded edge variable. -/
@[expose] def edgeSrc (q x : ℕ) : ℕ := x / gtNumVerts q

/-- Target endpoint `x % (27 * q)` of an encoded edge variable. -/
@[expose] def edgeDst (q x : ℕ) : ℕ := x % gtNumVerts q

/-- Ordering literal asserting `u ≺ v` in the tournament on `{0, …, 27 * q - 1}`. -/
@[expose] def ltLit (q u v : ℕ) : Literal ℕ :=
  if u < v then (edgeVar q u v, true) else (edgeVar q v u, false)

/-- Bucket `(a % 9, (b + m - a) % m, (c + m - b) % m)` of a tripartite triple `(a, b, c)`. -/
@[expose] def tripleBucket (q a b c : ℕ) : ℕ × ℕ × ℕ :=
  let m := gtClassSize q
  (a % 9, (b + m - a) % m, (c + m - b) % m)

/-- The edge `(u, v)` (`u < v`) assigned to spoil a tripartite triple with offsets `(a, b, c)`, if
the bucket decodes to an ordered pair `u < v`. -/
@[expose] def spoilerOf (q a b c : ℕ) : Option (ℕ × ℕ) :=
  let (r, d₁, d₂) := tripleBucket q a b c
  let u := gtVert q (r / 3) d₁
  let v := gtVert q (r % 3) d₂
  if u < v then some (u, v) else none

/-- Extract the offsets `(a, b, c)` of classes `0, 1, 2` if `{u, v, w}` has one vertex in each
class. -/
@[expose] def tripartiteOffsets (q u v w : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let m := gtClassSize q
  let ls := [u, v, w]
  match ls.find? (fun x => x / m == 0), ls.find? (fun x => x / m == 1),
      ls.find? (fun x => x / m == 2) with
  | some x₀, some x₁, some x₂ => some (x₀ % m, x₁ % m, x₂ % m)
  | _, _, _ => none

/-- The `t`-th disjoint spoiling triple class-0 offset (`t < q`) for edge `(u, v)`. -/
@[expose] def spoilingA (q u v t : ℕ) : ℕ :=
  9 * t + (3 * (u / gtClassSize q) + v / gtClassSize q)

/-- Class-1 offset of the `t`-th spoiling triple for `(u, v)`. -/
@[expose] def spoilingB (q u v t : ℕ) : ℕ :=
  (spoilingA q u v t + u % gtClassSize q) % gtClassSize q

/-- Class-2 offset of the `t`-th spoiling triple for `(u, v)`. -/
@[expose] def spoilingC (q u v t : ℕ) : ℕ :=
  (spoilingB q u v t + v % gtClassSize q) % gtClassSize q

/-- The no-maximum clause for vertex `u`: `⋁_{v ≠ u} (u ≺ v)`. -/
@[expose] def noMaxClause (q u : ℕ) : Clause ℕ :=
  ((List.range (gtNumVerts q)).filter (· ≠ u)).map (ltLit q u)

/-- The base transitivity clause for distinct `(u, v, w)`: `¬(u ≺ v) ∨ ¬(v ≺ w) ∨ (u ≺ w)`. -/
@[expose] def baseTransClause (q u v w : ℕ) : Clause ℕ :=
  [ltLit q v u, ltLit q w v, ltLit q u w]

/-- The transitivity clause(s) for distinct `(u, v, w)`: spoiled by its assigned edge `e` when
`{u, v, w}` is tripartite and `e` is not already one of the three edges of `{u, v, w}`. -/
@[expose] def transClausesFor (q u v w : ℕ) : CNF ℕ :=
  let base := baseTransClause q u v w
  match (tripartiteOffsets q u v w).bind fun (a, b, c) => spoilerOf q a b c with
  | some (e₁, e₂) =>
    let ev := edgeVar q e₁ e₂
    if ev ∈ Clause.vars base then [base]
    else [(ev, true) :: base, (ev, false) :: base]
  | none => [base]

/-- All no-maximum clauses of `spoiledGT q`. -/
@[expose] def noMaxClauses (q : ℕ) : CNF ℕ :=
  (List.range (gtNumVerts q)).map (noMaxClause q)

/-- All transitivity clauses (spoiled and unspoiled) of `spoiledGT q`. -/
@[expose] def transClauses (q : ℕ) : CNF ℕ :=
  (List.range (gtNumVerts q)).flatMap fun u =>
    (List.range (gtNumVerts q)).flatMap fun v =>
      (List.range (gtNumVerts q)).flatMap fun w =>
        if u ≠ v ∧ v ≠ w ∧ u ≠ w then transClausesFor q u v w else []

/-- **The spoiled ordering principle formula `spoiledGT q`** on `27 * q` vertices. -/
@[expose] def spoiledGT (q : ℕ) : CNF ℕ :=
  noMaxClauses q ++ transClauses q

/-! ### Elementary properties of vertices, edges, and spoiling triples -/

theorem gtNumVerts_eq (q : ℕ) : gtNumVerts q = 27 * q := rfl

theorem edgeVar_eq (q u v : ℕ) : edgeVar q u v = u * gtNumVerts q + v := rfl

theorem ltLit_of_lt {q u v : ℕ} (h : u < v) : ltLit q u v = (edgeVar q u v, true) := by
  simp [ltLit, h]

theorem ltLit_of_le {q u v : ℕ} (h : v ≤ u) : ltLit q u v = (edgeVar q v u, false) := by
  simp [ltLit, not_lt.2 h]

theorem tripartiteOffsets_eq_some {q u v w x₀ x₁ x₂ : ℕ}
    (h0 : [u, v, w].find? (fun x => x / gtClassSize q == 0) = some x₀)
    (h1 : [u, v, w].find? (fun x => x / gtClassSize q == 1) = some x₁)
    (h2 : [u, v, w].find? (fun x => x / gtClassSize q == 2) = some x₂) :
    tripartiteOffsets q u v w =
      some (x₀ % gtClassSize q, x₁ % gtClassSize q, x₂ % gtClassSize q) := by
  simp [tripartiteOffsets, h0, h1, h2]

theorem mem_noMaxClause {q u : ℕ} {l : Literal ℕ} :
    l ∈ noMaxClause q u ↔ ∃ v < gtNumVerts q, v ≠ u ∧ ltLit q u v = l := by
  simp [noMaxClause, and_assoc]

theorem length_noMaxClause_le (q u : ℕ) : (noMaxClause q u).length ≤ gtNumVerts q := by
  simp only [noMaxClause, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem mem_noMaxClauses {q : ℕ} {c : Clause ℕ} :
    c ∈ noMaxClauses q ↔ ∃ u < gtNumVerts q, noMaxClause q u = c := by
  simp [noMaxClauses]

theorem length_noMaxClauses (q : ℕ) : (noMaxClauses q).length = gtNumVerts q := by
  simp [noMaxClauses]

theorem mem_baseTransClause {q u v w : ℕ} {l : Literal ℕ} :
    l ∈ baseTransClause q u v w ↔ l = ltLit q v u ∨ l = ltLit q w v ∨ l = ltLit q u w := by
  simp [baseTransClause]

theorem length_baseTransClause (q u v w : ℕ) : (baseTransClause q u v w).length = 3 := rfl

theorem baseTransClause_subset_of_mem_transClausesFor {q u v w : ℕ} {c : Clause ℕ}
    (hc : c ∈ transClausesFor q u v w) : ∀ l ∈ baseTransClause q u v w, l ∈ c := by
  simp only [transClausesFor] at hc
  cases hsp : (tripartiteOffsets q u v w).bind fun (x, y, z) => spoilerOf q x y z with
  | none =>
    rw [hsp] at hc; simp only [List.mem_singleton] at hc; subst hc; exact fun _ h => h
  | some evp =>
    obtain ⟨p₁, p₂⟩ := evp
    rw [hsp] at hc; dsimp only at hc
    split_ifs at hc with hin
    · simp only [List.mem_singleton] at hc; subst hc; exact fun _ h => h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact fun _ h => List.mem_cons_of_mem _ h

theorem length_le_four_of_mem_transClausesFor {q u v w : ℕ} {c : Clause ℕ}
    (hc : c ∈ transClausesFor q u v w) : c.length ≤ 4 := by
  simp only [transClausesFor] at hc
  cases hsp : (tripartiteOffsets q u v w).bind fun (x, y, z) => spoilerOf q x y z with
  | none =>
    rw [hsp] at hc; simp only [List.mem_singleton] at hc; subst hc
    simp [baseTransClause]
  | some evp =>
    obtain ⟨p₁, p₂⟩ := evp
    rw [hsp] at hc; dsimp only at hc
    split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; simp [baseTransClause]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [baseTransClause]

theorem length_transClausesFor_le (q u v w : ℕ) : (transClausesFor q u v w).length ≤ 2 := by
  unfold transClausesFor
  cases (tripartiteOffsets q u v w).bind fun (a, b, c) => spoilerOf q a b c with
  | none => simp
  | some e =>
    obtain ⟨e₁, e₂⟩ := e
    dsimp only
    split_ifs <;> simp

theorem mem_vars_of_mem_transClausesFor_spoiler {q u v w a b c' e₁ e₂ : ℕ} {c : Clause ℕ}
    (htrip : tripartiteOffsets q u v w = some (a, b, c'))
    (hsp : spoilerOf q a b c' = some (e₁, e₂))
    (hc : c ∈ transClausesFor q u v w) : edgeVar q e₁ e₂ ∈ Clause.vars c := by
  simp only [transClausesFor, htrip, Option.bind_some, hsp] at hc
  split_ifs at hc with hin
  · simp only [List.mem_singleton] at hc; subst hc; exact hin
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Clause.mem_vars.2 ⟨true, List.mem_cons_self⟩
    · exact Clause.mem_vars.2 ⟨false, List.mem_cons_self⟩

theorem mem_transClauses {q : ℕ} {c : Clause ℕ} :
    c ∈ transClauses q ↔
      ∃ u < gtNumVerts q, ∃ v < gtNumVerts q, ∃ w < gtNumVerts q,
        u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ c ∈ transClausesFor q u v w := by
  simp only [transClauses, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, h⟩
    split_ifs at h with hdist
    · exact ⟨u, hu, v, hv, w, hw, hdist.1, hdist.2.1, hdist.2.2, h⟩
    · cases h
  · rintro ⟨u, hu, v, hv, w, hw, h1, h2, h3, hc⟩
    exact ⟨u, hu, v, hv, w, hw, by simp [h1, h2, h3, hc]⟩

private theorem length_flatMap_le_mul_gt {α β : Type*} (l : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ a ∈ l, (f a).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hK a List.mem_cons_self
    have ht := ih fun b hb => hK b (List.mem_cons_of_mem _ hb)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul t.length]
    omega

theorem length_transClauses_le (q : ℕ) : (transClauses q).length ≤ 2 * (gtNumVerts q) ^ 3 := by
  set n := gtNumVerts q
  unfold transClauses
  have hinner : ∀ u ∈ List.range n,
      ((List.range n).flatMap fun v => (List.range n).flatMap fun w =>
        if u ≠ v ∧ v ≠ w ∧ u ≠ w then transClausesFor q u v w else []).length ≤ 2 * n ^ 2 := by
    intro u _
    have hmid : ∀ v ∈ List.range n,
        ((List.range n).flatMap fun w =>
          if u ≠ v ∧ v ≠ w ∧ u ≠ w then transClausesFor q u v w else []).length ≤ 2 * n := by
      intro v _
      have hbot : ∀ w ∈ List.range n,
          (if u ≠ v ∧ v ≠ w ∧ u ≠ w then transClausesFor q u v w else []).length ≤ 2 := by
        intro w _
        split_ifs
        · exact length_transClausesFor_le q u v w
        · simp
      have := length_flatMap_le_mul_gt (List.range n) _ 2 hbot
      simp only [List.length_range] at this
      omega
    have := length_flatMap_le_mul_gt (List.range n) _ (2 * n) hmid
    simp only [List.length_range] at this
    calc _ ≤ n * (2 * n) := this
      _ = 2 * n ^ 2 := by ring
  have := length_flatMap_le_mul_gt (List.range n) _ (2 * n ^ 2) hinner
  simp only [List.length_range] at this
  calc _ ≤ n * (2 * n ^ 2) := this
    _ = 2 * n ^ 3 := by ring

theorem mem_spoiledGT {q : ℕ} {c : Clause ℕ} :
    c ∈ spoiledGT q ↔ c ∈ noMaxClauses q ∨ c ∈ transClauses q := by
  simp [spoiledGT]

theorem length_spoiledGT (q : ℕ) :
    (spoiledGT q).length = (noMaxClauses q).length + (transClauses q).length := by
  simp [spoiledGT]

theorem edgeSrc_edgeVar {q u v : ℕ} (hv : v < gtNumVerts q) :
    edgeSrc q (edgeVar q u v) = u := by
  simp only [edgeSrc, edgeVar]
  have hn : 0 < gtNumVerts q := Nat.zero_lt_of_lt hv
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

theorem edgeDst_edgeVar {q u v : ℕ} (hv : v < gtNumVerts q) :
    edgeDst q (edgeVar q u v) = v := by
  simp only [edgeDst, edgeVar]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

theorem edgeVar_inj {q u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ < gtNumVerts q) (hv₂ : v₂ < gtNumVerts q)
    (heq : edgeVar q u₁ v₁ = edgeVar q u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · rw [← edgeSrc_edgeVar (u := u₁) hv₁, ← edgeSrc_edgeVar (u := u₂) hv₂, heq]
  · rw [← edgeDst_edgeVar (u := u₁) hv₁, ← edgeDst_edgeVar (u := u₂) hv₂, heq]

theorem ltLit_fst {q u v : ℕ} : (ltLit q u v).1 = edgeVar q (min u v) (max u v) := by
  simp only [ltLit]
  split_ifs with h
  · rw [min_eq_left h.le, max_eq_right h.le]
  · rw [min_eq_right (Nat.le_of_not_lt h), max_eq_left (Nat.le_of_not_lt h)]

theorem ltLit_symm {q u v : ℕ} (hne : u ≠ v) :
    ltLit q v u = ((ltLit q u v).1, !(ltLit q u v).2) := by
  simp only [ltLit]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · omega

theorem ltLit_fst_inj {q u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ < gtNumVerts q) (hv₁ : v₁ < gtNumVerts q)
    (hu₂ : u₂ < gtNumVerts q) (hv₂ : v₂ < gtNumVerts q)
    (heq : (ltLit q u₁ v₁).1 = (ltLit q u₂ v₂).1) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  rw [ltLit_fst, ltLit_fst] at heq
  have hm := edgeVar_inj (max_lt hu₁ hv₁) (max_lt hu₂ hv₂) heq
  rcases le_total u₁ v₁ with h1 | h1 <;> rcases le_total u₂ v₂ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2] at hm
    exact Or.inl hm
  · rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2] at hm
    exact Or.inr ⟨hm.1, hm.2⟩
  · rw [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2] at hm
    exact Or.inr ⟨hm.2, hm.1⟩
  · rw [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2] at hm
    exact Or.inl ⟨hm.2, hm.1⟩

private theorem div_lt_three_of_lt_gtNumVerts {q u : ℕ} (hu : u < gtNumVerts q) :
    u / gtClassSize q < 3 := by
  by_contra h
  have hge : 3 ≤ u / gtClassSize q := Nat.le_of_not_lt h
  have h1 : gtClassSize q * 3 ≤ gtClassSize q * (u / gtClassSize q) :=
    Nat.mul_le_mul_left (gtClassSize q) hge
  have h2 : gtClassSize q * (u / gtClassSize q) ≤ u := Nat.mul_div_le u (gtClassSize q)
  simp only [gtClassSize, gtNumVerts] at h1 h2 hu
  omega

private theorem add_mod_sub_mod {m a d : ℕ} (ha : a < m) (hd : d < m) :
    ((a + d) % m + m - a) % m = d := by
  by_cases hsum : a + d < m
  · rw [Nat.mod_eq_of_lt hsum]
    have h1 : a + d + m - a = d + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hge : m ≤ a + d := Nat.le_of_not_lt hsum
    have hlt2 : a + d - m < m := by omega
    have hmod : (a + d) % m = a + d - m := by
      calc (a + d) % m = ((a + d - m) + m) % m := by congr 1; omega
        _ = (a + d - m) % m := Nat.add_mod_right _ _
        _ = a + d - m := Nat.mod_eq_of_lt hlt2
    rw [hmod]
    have h2 : a + d - m + m - a = d := by omega
    rw [h2, Nat.mod_eq_of_lt hd]

theorem spoilingA_lt {q u v t : ℕ} (hu : u < gtNumVerts q) (hv : v < gtNumVerts q) (ht : t < q) :
    spoilingA q u v t < gtClassSize q := by
  have h1 : u / gtClassSize q < 3 := div_lt_three_of_lt_gtNumVerts hu
  have h2 : v / gtClassSize q < 3 := div_lt_three_of_lt_gtNumVerts hv
  simp only [spoilingA, gtClassSize] at h1 h2 ⊢
  omega

theorem spoilingB_lt {q u v t : ℕ} (hq : 1 ≤ q) : spoilingB q u v t < gtClassSize q :=
  Nat.mod_lt _ (by simp [gtClassSize]; omega)

theorem spoilingC_lt {q u v t : ℕ} (hq : 1 ≤ q) : spoilingC q u v t < gtClassSize q :=
  Nat.mod_lt _ (by simp [gtClassSize]; omega)

theorem spoilerOf_spoiling {q u v t : ℕ} (hq : 1 ≤ q) (huv : u < v)
    (hv : v < gtNumVerts q) (ht : t < q) :
    spoilerOf q (spoilingA q u v t) (spoilingB q u v t) (spoilingC q u v t) = some (u, v) := by
  have hu : u < gtNumVerts q := huv.trans hv
  have hm_pos : 0 < gtClassSize q := by simp [gtClassSize]; omega
  have ha_lt : spoilingA q u v t < gtClassSize q := spoilingA_lt hu hv ht
  have hb_lt : spoilingB q u v t < gtClassSize q := spoilingB_lt hq
  have hcu : u / gtClassSize q < 3 := div_lt_three_of_lt_gtNumVerts hu
  have hcv : v / gtClassSize q < 3 := div_lt_three_of_lt_gtNumVerts hv
  have hr_lt : 3 * (u / gtClassSize q) + v / gtClassSize q < 9 := by omega
  have hr_mod : spoilingA q u v t % 9 = 3 * (u / gtClassSize q) + v / gtClassSize q := by
    simp only [spoilingA]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hd1 : (spoilingB q u v t + gtClassSize q - spoilingA q u v t) % gtClassSize q =
      u % gtClassSize q :=
    add_mod_sub_mod ha_lt (Nat.mod_lt u hm_pos)
  have hd2 : (spoilingC q u v t + gtClassSize q - spoilingB q u v t) % gtClassSize q =
      v % gtClassSize q :=
    add_mod_sub_mod hb_lt (Nat.mod_lt v hm_pos)
  have hu_rec : gtVert q ((3 * (u / gtClassSize q) + v / gtClassSize q) / 3) (u % gtClassSize q) =
      u := by
    have hdiv : (3 * (u / gtClassSize q) + v / gtClassSize q) / 3 = u / gtClassSize q := by
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hcv, Nat.add_zero]
    rw [gtVert, hdiv, Nat.mul_comm, Nat.div_add_mod]
  have hv_rec : gtVert q ((3 * (u / gtClassSize q) + v / gtClassSize q) % 3) (v % gtClassSize q) =
      v := by
    have hmod : (3 * (u / gtClassSize q) + v / gtClassSize q) % 3 = v / gtClassSize q := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcv]
    rw [gtVert, hmod, Nat.mul_comm, Nat.div_add_mod]
  simp only [spoilerOf, tripleBucket, hr_mod, hd1, hd2, hu_rec, hv_rec, huv, ↓reduceIte]

theorem gtVert_lt {q c i : ℕ} (hc : c < 3) (hi : i < gtClassSize q) :
    gtVert q c i < gtNumVerts q := by
  have hcm : c * gtClassSize q ≤ 2 * gtClassSize q :=
    Nat.mul_le_mul_right (gtClassSize q) (by omega)
  simp only [gtVert, gtClassSize, gtNumVerts] at hi hcm ⊢
  omega

theorem gtVert_div {q c i : ℕ} (hi : i < gtClassSize q) :
    gtVert q c i / gtClassSize q = c := by
  have hm : 0 < gtClassSize q := Nat.zero_lt_of_lt hi
  simp only [gtVert]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem gtVert_mod {q c i : ℕ} (hi : i < gtClassSize q) :
    gtVert q c i % gtClassSize q = i := by
  simp only [gtVert]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- The `q` spoiling triples for a fixed edge `(u, v)` are pairwise vertex-disjoint. -/
theorem spoiling_triples_disjoint {q u v t₁ t₂ : ℕ} (hq : 1 ≤ q)
    (hu : u < gtNumVerts q) (hv : v < gtNumVerts q) (ht₁ : t₁ < q) (ht₂ : t₂ < q)
    (hne : t₁ ≠ t₂) :
    ∀ c₁ c₂ : ℕ, c₁ < 3 → c₂ < 3 →
      let o := fun c t =>
        if c = 0 then spoilingA q u v t
        else if c = 1 then spoilingB q u v t
        else spoilingC q u v t
      gtVert q c₁ (o c₁ t₁) ≠ gtVert q c₂ (o c₂ t₂) := by
  intro c₁ c₂ hc₁ hc₂ o heq
  have ho_lt : ∀ c t, t < q → o c t < gtClassSize q := by
    intro c t ht
    simp only [o]
    split_ifs
    · exact spoilingA_lt hu hv ht
    · exact spoilingB_lt hq
    · exact spoilingC_lt hq
  have hc_eq : c₁ = c₂ := by
    have h1 := congrArg (· / gtClassSize q) heq
    rwa [gtVert_div (ho_lt c₁ t₁ ht₁), gtVert_div (ho_lt c₂ t₂ ht₂)] at h1
  subst hc_eq
  have hi_eq : o c₁ t₁ = o c₁ t₂ := by
    have h1 := congrArg (· % gtClassSize q) heq
    rwa [gtVert_mod (ho_lt c₁ t₁ ht₁), gtVert_mod (ho_lt c₁ t₂ ht₂)] at h1
  have hmod_inj : ∀ k : ℕ, (9 * t₁ + k) % (9 * q) = (9 * t₂ + k) % (9 * q) → t₁ = t₂ := by
    intro k hmeq
    have h1 : (9 * t₁ + k) % (9 * q) = (9 * t₁ + k % (9 * q)) % (9 * q) := by
      rw [Nat.add_mod, Nat.add_mod (9 * t₁) (k % (9 * q)), Nat.mod_mod]
    have h2 : (9 * t₂ + k) % (9 * q) = (9 * t₂ + k % (9 * q)) % (9 * q) := by
      rw [Nat.add_mod, Nat.add_mod (9 * t₂) (k % (9 * q)), Nat.mod_mod]
    rw [h1, h2] at hmeq
    set k' := k % (9 * q)
    have hk' : k' < 9 * q := Nat.mod_lt k (by omega)
    have hlt1 : 9 * t₁ < 9 * q := by omega
    have hlt2 : 9 * t₂ < 9 * q := by omega
    have hsub_mod : ∀ a : ℕ, a < 9 * q → ¬ a + k' < 9 * q →
        (a + k') % (9 * q) = a + k' - 9 * q := fun a ha hge => by
      have hlt : a + k' - 9 * q < 9 * q := by omega
      calc (a + k') % (9 * q) = ((a + k' - 9 * q) + 9 * q) % (9 * q) := by congr 1; omega
        _ = (a + k' - 9 * q) % (9 * q) := Nat.add_mod_right _ _
        _ = a + k' - 9 * q := Nat.mod_eq_of_lt hlt
    by_cases ha1 : 9 * t₁ + k' < 9 * q <;> by_cases ha2 : 9 * t₂ + k' < 9 * q
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmeq; omega
    · rw [Nat.mod_eq_of_lt ha1, hsub_mod (9 * t₂) hlt2 ha2] at hmeq; omega
    · rw [hsub_mod (9 * t₁) hlt1 ha1, Nat.mod_eq_of_lt ha2] at hmeq; omega
    · rw [hsub_mod (9 * t₁) hlt1 ha1, hsub_mod (9 * t₂) hlt2 ha2] at hmeq; omega
  have h1 : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 := by omega
  rcases h1 with rfl | rfl | rfl
  · simp only [o, ↓reduceIte, spoilingA] at hi_eq; omega
  · simp only [o, Nat.one_ne_zero, ↓reduceIte, spoilingB, spoilingA, gtClassSize] at hi_eq
    apply hne
    apply hmod_inj (3 * (u / (9 * q)) + v / (9 * q) + u % (9 * q))
    simpa [Nat.add_assoc] using hi_eq
  · simp only [o, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      spoilingC, spoilingB, spoilingA, gtClassSize] at hi_eq
    have hreduce : ∀ a b : ℕ, (a % (9 * q) + b) % (9 * q) = (a + b) % (9 * q) := fun a b => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hreduce, hreduce] at hi_eq
    apply hne
    apply hmod_inj (3 * (u / (9 * q)) + v / (9 * q) + u % (9 * q) + v % (9 * q))
    simpa [Nat.add_assoc] using hi_eq

/-- Every clause of `spoiledGT q` is non-tautological. -/
theorem spoiledGT_not_isTautology (q : ℕ) :
    ∀ c ∈ spoiledGT q, ¬ Clause.IsTautology c := by
  intro c hc
  rw [spoiledGT, List.mem_append] at hc
  rcases hc with hnm | htr
  · rw [noMaxClauses, List.mem_map] at hnm
    obtain ⟨u, hu, rfl⟩ := hnm
    rw [List.mem_range] at hu
    rintro ⟨x, h1, h2⟩
    simp only [noMaxClause, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      at h1 h2
    obtain ⟨v₁, ⟨hv₁, hne₁⟩, heq₁⟩ := h1
    obtain ⟨v₂, ⟨hv₂, hne₂⟩, heq₂⟩ := h2
    have hfst : (ltLit q u v₁).1 = (ltLit q u v₂).1 := by rw [heq₁, heq₂]
    rcases ltLit_fst_inj hu hv₁ hu hv₂ hfst with ⟨-, rfl⟩ | ⟨huv, -⟩
    · rw [heq₁] at heq₂; cases heq₂
    · exact hne₂ huv.symm
  · rw [transClauses, List.mem_flatMap] at htr
    obtain ⟨u, hu, htr⟩ := htr
    rw [List.mem_flatMap] at htr
    obtain ⟨v, hv, htr⟩ := htr
    rw [List.mem_flatMap] at htr
    obtain ⟨w, hw, htr⟩ := htr
    rw [List.mem_range] at hu hv hw
    split_ifs at htr with hdist
    · obtain ⟨huv, hvw, huw⟩ := hdist
      have hbase_nt : ¬ Clause.IsTautology (baseTransClause q u v w) := by
        rintro ⟨x, h1, h2⟩
        simp only [baseTransClause, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        have hpair : ∀ {a₁ b₁ a₂ b₂ : ℕ},
            a₁ < gtNumVerts q → b₁ < gtNumVerts q → a₂ < gtNumVerts q → b₂ < gtNumVerts q →
            (x, true) = ltLit q a₁ b₁ → (x, false) = ltLit q a₂ b₂ →
            (a₁ = b₂ ∧ b₁ = a₂) ∨ (a₁ = a₂ ∧ b₁ = b₂) := by
          intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ e1 e2
          have hf : (ltLit q a₁ b₁).1 = (ltLit q a₂ b₂).1 := by rw [← e1, ← e2]
          rcases ltLit_fst_inj ha₁ hb₁ ha₂ hb₂ hf with h | h
          · exact Or.inr h
          · exact Or.inl h
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exact Bool.noConfusion (congrArg Prod.snd (h1.trans h2.symm))
        · rcases hpair hv hu hw hv h1 h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        · rcases hpair hv hu hu hw h1 h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        · rcases hpair hw hv hv hu h1 h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        · exact Bool.noConfusion (congrArg Prod.snd (h1.trans h2.symm))
        · rcases hpair hw hv hu hw h1 h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        · rcases hpair hu hw hv hu h1 h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        · rcases hpair hu hw hw hv h1 h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        · exact Bool.noConfusion (congrArg Prod.snd (h1.trans h2.symm))
      simp only [transClausesFor] at htr
      cases hsp : (tripartiteOffsets q u v w).bind fun (a, b, c) => spoilerOf q a b c with
      | none =>
        rw [hsp] at htr
        simp only [List.mem_singleton] at htr
        subst htr; exact hbase_nt
      | some e =>
        obtain ⟨e₁, e₂⟩ := e
        rw [hsp] at htr
        dsimp only at htr
        split_ifs at htr with hin
        · simp only [List.mem_singleton] at htr
          subst htr; exact hbase_nt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
          rcases htr with rfl | rfl
          · rintro ⟨x, h1, h2⟩
            simp only [List.mem_cons] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · injection h2 with _ hf; cases hf
            · injection h1 with hx _
              exact hin (hx ▸ Clause.mem_vars.2 ⟨false, h2⟩)
            · injection h2 with _ hf; cases hf
            · exact hbase_nt ⟨x, h1, h2⟩
          · rintro ⟨x, h1, h2⟩
            simp only [List.mem_cons] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · injection h1 with _ hf; cases hf
            · injection h1 with _ hf; cases hf
            · injection h2 with hx _
              exact hin (hx ▸ Clause.mem_vars.2 ⟨true, h1⟩)
            · exact hbase_nt ⟨x, h1, h2⟩
    · simp at htr

/-- Every variable occurring in `spoiledGT q` is `edgeVar q a b` for some `a < b < 27 * q`. -/
theorem mem_vars_spoiledGT {q x : ℕ} (hx : x ∈ (spoiledGT q).vars) :
    ∃ a b, a < b ∧ b < gtNumVerts q ∧ x = edgeVar q a b := by
  obtain ⟨c, hc, pol, hl⟩ := CNF.mem_vars.1 hx
  have hlt_var : ∀ {u v : ℕ}, u < gtNumVerts q → v < gtNumVerts q → u ≠ v →
      ∃ a b, a < b ∧ b < gtNumVerts q ∧ (ltLit q u v).1 = edgeVar q a b := by
    intro u v hu hv hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, hv, by simp [ltLit, h]⟩
    · exact ⟨v, u, h, hu, by simp [ltLit, not_lt.2 h.le]⟩
  rw [spoiledGT, List.mem_append] at hc
  rcases hc with hnm | htr
  · rw [noMaxClauses, List.mem_map] at hnm
    obtain ⟨u, hu, rfl⟩ := hnm
    rw [List.mem_range] at hu
    simp only [noMaxClause, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hl
    obtain ⟨v, ⟨hv, hne⟩, heq⟩ := hl
    have hfst : x = (ltLit q u v).1 := (congrArg Prod.fst heq).symm
    rw [hfst]; exact hlt_var hu hv hne.symm
  · rw [transClauses, List.mem_flatMap] at htr
    obtain ⟨u, hu, htr⟩ := htr
    rw [List.mem_flatMap] at htr
    obtain ⟨v, hv, htr⟩ := htr
    rw [List.mem_flatMap] at htr
    obtain ⟨w, hw, htr⟩ := htr
    rw [List.mem_range] at hu hv hw
    split_ifs at htr with hdist
    · obtain ⟨huv, hvw, huw⟩ := hdist
      have hbase_v : ∀ l ∈ baseTransClause q u v w,
          ∃ a b, a < b ∧ b < gtNumVerts q ∧ l.1 = edgeVar q a b := by
        intro l hlb
        simp only [baseTransClause, List.mem_cons, List.not_mem_nil, or_false] at hlb
        rcases hlb with rfl | rfl | rfl
        · exact hlt_var hv hu huv.symm
        · exact hlt_var hw hv hvw.symm
        · exact hlt_var hu hw huw
      simp only [transClausesFor] at htr
      cases hsp : (tripartiteOffsets q u v w).bind fun (a, b, c) => spoilerOf q a b c with
      | none =>
        rw [hsp] at htr; simp only [List.mem_singleton] at htr; subst htr
        exact hbase_v (x, pol) hl
      | some e =>
        obtain ⟨e₁, e₂⟩ := e
        rw [hsp] at htr; dsimp only at htr
        have he_lt : e₁ < e₂ ∧ e₂ < gtNumVerts q := by
          obtain ⟨⟨a, b, c'⟩, -, hso⟩ := Option.bind_eq_some_iff.1 hsp
          simp only [spoilerOf] at hso
          split_ifs at hso with hlt
          injection hso with heq
          injection heq with h1 h2
          subst h1; subst h2
          refine ⟨hlt, gtVert_lt (Nat.mod_lt _ (by decide)) ?_⟩
          by_cases hq0 : q = 0
          · subst hq0; simp [gtNumVerts] at hu
          · simp only [tripleBucket]
            exact Nat.mod_lt _ (by simp [gtClassSize]; omega)
        split_ifs at htr with hin
        · simp only [List.mem_singleton] at htr; subst htr; exact hbase_v (x, pol) hl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
          rcases htr with rfl | rfl <;>
          · rcases List.mem_cons.1 hl with heq | hlb
            · exact ⟨e₁, e₂, he_lt.1, he_lt.2, congrArg Prod.fst heq⟩
            · exact hbase_v (x, pol) hlb
    · simp at htr

/-! ### Cubic-size general resolution refutation of `spoiledGT q` (Stålmarck) -/

/-- Partial no-maximum clause `P(k, u) = ⋁_{w < k, w ≠ u} (u ≺ w)`. -/
private def partialNoMax (q k u : ℕ) : Clause ℕ :=
  ((List.range k).filter (· ≠ u)).map (ltLit q u)

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
    omega

private theorem isResDAG_append_init {V : Type*} {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {c : Clause V} (hc : ∃ d ∈ φ, Clause.SetEq d c) :
    IsResDAG φ (steps ++ [⟨c, .init⟩]) := by
  intro k hk
  by_cases hks : k < steps.length
  · obtain ⟨_, hval⟩ := h k hks
    refine ⟨hk, ?_⟩
    rw [List.getElem_append_left hks]
    cases hj : steps[k].just with
    | init => simpa [hj] using hval
    | resolve i j x =>
      rw [hj] at hval; obtain ⟨hi, hjk, hres⟩ := hval
      refine ⟨hi, hjk, ?_⟩
      simpa [List.getElem_append_left (hi.trans hks),
        List.getElem_append_left (hjk.trans hks)] using hres
  · have hkeq : k = steps.length := by simp at hk; omega
    subst hkeq
    refine ⟨hk, ?_⟩
    simpa using hc

private theorem isResDAG_append_resolve {V : Type*} {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {i j : ℕ} {x : V} {r : Clause V}
    (hi : i < steps.length) (hj : j < steps.length)
    (hres : IsResolvent steps[i].clause steps[j].clause r x) :
    IsResDAG φ (steps ++ [⟨r, .resolve i j x⟩]) := by
  intro k hk
  by_cases hks : k < steps.length
  · obtain ⟨_, hval⟩ := h k hks
    refine ⟨hk, ?_⟩
    rw [List.getElem_append_left hks]
    cases hj' : steps[k].just with
    | init => simpa [hj'] using hval
    | resolve a b y =>
      rw [hj'] at hval; obtain ⟨ha, hb, hr⟩ := hval
      refine ⟨ha, hb, ?_⟩
      simpa [List.getElem_append_left (ha.trans hks),
        List.getElem_append_left (hb.trans hks)] using hr
  · have hkeq : k = steps.length := by simp at hk; omega
    subst hkeq
    refine ⟨hk, ?_⟩
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hi, hj, ?_⟩
    simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hres

/-- Step 1 of Stålmarck's refutation: derive all unspoiled base transitivity clauses
`baseTransClause q u v w` in at most `3 * (gtNumVerts q) ^ 3` steps. -/
private theorem build_baseTrans_dag (q : ℕ) :
    ∃ dagT : List (ResStep ℕ),
      IsResDAG (spoiledGT q) dagT ∧
      dagT.length ≤ 3 * (gtNumVerts q) ^ 3 ∧
      ∀ u v w, u < gtNumVerts q → v < gtNumVerts q → w < gtNumVerts q →
        u ≠ v → v ≠ w → u ≠ w →
        ∃ (idx : ℕ) (hidx : idx < dagT.length),
          Clause.SetEq (dagT[idx]'hidx).clause (baseTransClause q u v w) := by
  classical
  set n := gtNumVerts q
  let allTriples : List (ℕ × ℕ × ℕ) :=
    (List.range n).flatMap fun u =>
      (List.range n).flatMap fun v =>
        (List.range n).filterMap fun w =>
          if u ≠ v ∧ v ≠ w ∧ u ≠ w then some (u, v, w) else none
  have hall_len : allTriples.length ≤ n ^ 3 := by
    have h1 : ∀ u, ((List.range n).flatMap fun v =>
        (List.range n).filterMap fun w =>
          if u ≠ v ∧ v ≠ w ∧ u ≠ w then some (u, v, w) else none).length ≤ n * n := by
      intro u
      rw [List.length_flatMap]
      calc ((List.range n).map _).sum ≤ ((List.range n).map (fun _ => n)).sum :=
            list_sum_map_le _ _ _ fun v _ => (List.length_filterMap_le _ _).trans (by simp)
        _ = n * n := by rw [sum_map_const, List.length_range]
    rw [List.length_flatMap]
    calc ((List.range n).map _).sum ≤ ((List.range n).map (fun _ => n * n)).sum :=
          list_sum_map_le _ _ _ fun u _ => h1 u
      _ = n * (n * n) := by rw [sum_map_const, List.length_range]
      _ = n ^ 3 := by ring
  have hbuild : ∀ (ts : List (ℕ × ℕ × ℕ)),
      (∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) →
      ∃ dag : List (ResStep ℕ),
        IsResDAG (spoiledGT q) dag ∧
        dag.length ≤ 3 * ts.length ∧
        ∀ t ∈ ts, ∃ (idx : ℕ) (hidx : idx < dag.length),
          Clause.SetEq (dag[idx]'hidx).clause (baseTransClause q t.1 t.2.1 t.2.2) := by
    intro ts
    induction ts with
    | nil =>
      intro _; exact ⟨[], fun k hk => absurd hk (Nat.not_lt_zero _), by simp, by simp⟩
    | cons t rest ih =>
      intro hts
      obtain ⟨u, v, w⟩ := t
      obtain ⟨hu, hv, hw, huv, hvw, huw⟩ := hts (u, v, w) List.mem_cons_self
      obtain ⟨dag, hdag, hlen, hmem⟩ := ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
      have htrans_mem : ∀ c ∈ transClausesFor q u v w, c ∈ spoiledGT q := by
        intro c hc
        rw [spoiledGT, List.mem_append]; right
        rw [transClauses, List.mem_flatMap]
        exact ⟨u, List.mem_range.2 hu, List.mem_flatMap.2 ⟨v, List.mem_range.2 hv,
          List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, by simp [huv, hvw, huw, hc]⟩⟩⟩
      have hstep : ∃ (dag' : List (ResStep ℕ)) (hlen_ge : dag.length ≤ dag'.length),
          IsResDAG (spoiledGT q) dag' ∧
          dag'.length ≤ dag.length + 3 ∧
          (∀ p (hp : p < dag.length), dag'[p]'(hp.trans_le hlen_ge) = dag[p]) ∧
          ∃ (idx : ℕ) (hidx : idx < dag'.length),
            Clause.SetEq (dag'[idx]'hidx).clause (baseTransClause q u v w) := by
        cases hsp : (tripartiteOffsets q u v w).bind fun (a, b, c) => spoilerOf q a b c with
        | none =>
          have hmem_base : baseTransClause q u v w ∈ spoiledGT q :=
            htrans_mem _ (by simp [transClausesFor, hsp])
          refine ⟨dag ++ [⟨baseTransClause q u v w, .init⟩], by simp,
            isResDAG_append_init hdag ⟨_, hmem_base, Clause.SetEq.refl _⟩,
            by simp, fun p hp => List.getElem_append_left hp,
            dag.length, by simp, by simp [Clause.SetEq.refl]⟩
        | some e =>
          obtain ⟨e₁, e₂⟩ := e
          by_cases hin : edgeVar q e₁ e₂ ∈ Clause.vars (baseTransClause q u v w)
          · have hmem_base : baseTransClause q u v w ∈ spoiledGT q :=
              htrans_mem _ (by simp only [transClausesFor, hsp]; rw [ite_eq_left hin]; simp)
            refine ⟨dag ++ [⟨baseTransClause q u v w, .init⟩], by simp,
              isResDAG_append_init hdag ⟨_, hmem_base, Clause.SetEq.refl _⟩,
              by simp, fun p hp => List.getElem_append_left hp,
              dag.length, by simp, by simp [Clause.SetEq.refl]⟩
          · set ev := edgeVar q e₁ e₂
            set base := baseTransClause q u v w
            have hmem1 : (ev, true) :: base ∈ spoiledGT q :=
              htrans_mem _ (by
                simp only [transClausesFor, hsp]
                rw [ite_eq_right hin]; simp [ev, base])
            have hmem2 : (ev, false) :: base ∈ spoiledGT q :=
              htrans_mem _ (by
                simp only [transClausesFor, hsp]
                rw [ite_eq_right hin]; simp [ev, base])
            let dag1 := dag ++ [⟨(ev, true) :: base, .init⟩]
            let dag2 := dag1 ++ [⟨(ev, false) :: base, .init⟩]
            have hdag1 := isResDAG_append_init hdag ⟨_, hmem1, Clause.SetEq.refl _⟩
            have hdag2 := isResDAG_append_init hdag1 ⟨_, hmem2, Clause.SetEq.refl _⟩
            have hno_t : (ev, true) ∉ base := fun hm => hin (Clause.mem_vars.2 ⟨true, hm⟩)
            have hno_f : (ev, false) ∉ base := fun hm => hin (Clause.mem_vars.2 ⟨false, hm⟩)
            have hres : IsResolvent (dag2[dag.length]'(by simp [dag2, dag1])).clause
                (dag2[dag.length + 1]'(by simp [dag2, dag1])).clause base ev := by
              have hc1 : (dag2[dag.length]'(by simp [dag2, dag1])).clause = (ev, true) :: base := by
                simp [dag2, dag1]
              have hc2 : (dag2[dag.length + 1]'(by simp [dag2, dag1])).clause =
                  (ev, false) :: base := by
                simp [dag2, dag1]
              rw [hc1, hc2]
              refine ⟨List.mem_cons_self, by simp [hno_f], List.mem_cons_self, by simp [hno_t],
                fun l => ?_⟩
              simp only [List.mem_cons]
              constructor
              · intro hl
                exact Or.inl ⟨Or.inr hl, fun heq => hno_t (heq ▸ hl)⟩
              · rintro (⟨rfl | hl, hne⟩ | ⟨rfl | hl, hne⟩)
                · exact absurd rfl hne
                · exact hl
                · exact absurd rfl hne
                · exact hl
            let dag3 := dag2 ++ [⟨base, .resolve dag.length (dag.length + 1) ev⟩]
            have hdag3 := isResDAG_append_resolve hdag2 (by simp) (by simp) hres
            refine ⟨dag3, by simp [dag3, dag2, dag1], hdag3, by simp [dag3, dag2, dag1],
              fun p hp => ?_, dag.length + 2, by simp [dag3, dag2, dag1], ?_⟩
            · simp only [dag3, dag2, dag1]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left hp]
            · have : (dag3[dag.length + 2]'(by simp [dag3, dag2, dag1])).clause = base := by
                simp [dag3, dag2, dag1]
              rw [this]; exact Clause.SetEq.refl _
      obtain ⟨dag', hlen_ge, hdag', hlen', hpres', idx', hidx', hcl'⟩ := hstep
      refine ⟨dag', hdag', by simp only [List.length_cons]; omega, fun t' ht' => ?_⟩
      rcases List.mem_cons.1 ht' with rfl | ht''
      · exact ⟨idx', hidx', hcl'⟩
      · obtain ⟨idx, hidx, hcl⟩ := hmem t' ht''
        exact ⟨idx, hidx.trans_le hlen_ge, by rwa [hpres' idx hidx]⟩
  obtain ⟨dagT, hdagT, hlenT, hmemT⟩ := hbuild allTriples (by
    intro ⟨u, v, w⟩ ht
    simp only [allTriples, List.mem_flatMap, List.mem_range, List.mem_filterMap] at ht
    obtain ⟨u', hu', v', hv', w', hw', hif⟩ := ht
    split_ifs at hif with hcond
    injection hif with heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨hu', hv', hw', hcond⟩)
  refine ⟨dagT, hdagT, by omega, fun u v w hu hv hw huv hvw huw => ?_⟩
  exact hmemT (u, v, w) (by
    simp only [allTriples, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    exact ⟨u, hu, v, hv, w, hw, by simp [huv, hvw, huw]⟩)

/-- One Stålmarck elimination step: given `partialNoMax q (k + 1) u` and `partialNoMax q (k + 1) k`
along with all base transitivity clauses, derive `partialNoMax q k u` in at most `k` steps. -/
private theorem stalmarck_elim_one {q k u : ℕ} (hk_lt : k < gtNumVerts q) (hu_k : u < k)
    {dag : List (ResStep ℕ)} (hdag : IsResDAG (spoiledGT q) dag)
    (htr : ∀ a b c, a < gtNumVerts q → b < gtNumVerts q → c < gtNumVerts q →
      a ≠ b → b ≠ c → a ≠ c →
      ∃ (idx : ℕ) (hidx : idx < dag.length),
        Clause.SetEq (dag[idx]'hidx).clause (baseTransClause q a b c))
    (hpu : ∃ (idx : ℕ) (hidx : idx < dag.length),
      Clause.SetEq (dag[idx]'hidx).clause (partialNoMax q (k + 1) u))
    (hpk : ∃ (idx : ℕ) (hidx : idx < dag.length),
      Clause.SetEq (dag[idx]'hidx).clause (partialNoMax q (k + 1) k)) :
    ∃ (dag' : List (ResStep ℕ)) (hlen_ge : dag.length ≤ dag'.length),
      IsResDAG (spoiledGT q) dag' ∧
      dag'.length ≤ dag.length + k ∧
      (∀ p (hp : p < dag.length), dag'[p]'(hp.trans_le hlen_ge) = dag[p]) ∧
      ∃ (idx : ℕ) (hidx : idx < dag'.length),
        Clause.SetEq (dag'[idx]'hidx).clause (partialNoMax q k u) := by
  classical
  set n := gtNumVerts q
  have hu_n : u < n := hu_k.trans hk_lt
  let targets : List ℕ := (List.range k).filter (· ≠ u)
  have htargets_len : targets.length ≤ k - 1 := by
    have hmem_u : u ∈ List.range k := List.mem_range.2 hu_k
    have hnodup : (List.range k).Nodup := List.nodup_range
    have hcard : targets.toFinset.card ≤ k - 1 := by
      have hsub : targets.toFinset ⊆ (List.range k).toFinset.erase u := by
        intro w hw
        simp only [targets, List.mem_toFinset, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hw
        exact Finset.mem_erase.2 ⟨hw.2, List.mem_toFinset.2 (List.mem_range.2 hw.1)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hmem_u),
        List.toFinset_card_of_nodup hnodup, List.length_range] at hc
      exact hc
    rwa [List.toFinset_card_of_nodup (hnodup.filter _)] at hcard
  have hloop : ∀ (rem done : List ℕ) (d : List (ResStep ℕ)) (cur : ℕ),
      rem.Nodup →
      (∀ w ∈ rem, w < k ∧ w ≠ u) →
      (∀ w ∈ done, w < k ∧ w ≠ u) →
      (∀ w ∈ rem, w ∉ done) →
      IsResDAG (spoiledGT q) d →
      ∀ (hle_d : dag.length ≤ d.length),
      (∀ p (hp : p < dag.length), d[p]'(hp.trans_le hle_d) = dag[p]) →
      ∀ (hcur : cur < d.length),
      (∀ l, l ∈ (d[cur]'hcur).clause ↔
        l = ltLit q k u ∨ (∃ w ∈ rem, l = ltLit q k w) ∨ (∃ w ∈ done, l = ltLit q u w)) →
      ∃ (d' : List (ResStep ℕ)) (cur' : ℕ) (hlen_ge : d.length ≤ d'.length)
          (hcur' : cur' < d'.length),
        IsResDAG (spoiledGT q) d' ∧
        d'.length ≤ d.length + rem.length ∧
        (∀ p (hp : p < d.length), d'[p]'(hp.trans_le hlen_ge) = d[p]) ∧
        ∀ l, l ∈ (d'[cur']'hcur').clause ↔
          l = ltLit q k u ∨ ∃ w ∈ rem ++ done, l = ltLit q u w := by
    intro rem
    induction rem with
    | nil =>
      intro done d cur _ _ _ _ hd _ _ hcur hcl
      exact ⟨d, cur, le_rfl, hcur, hd, by simp, fun _ _ => rfl, fun l => by simpa using hcl l⟩
    | cons w ws ih =>
      intro done d cur hnodup hrem hdone hdisj hd hle_d hpres hcur hcl
      rw [List.nodup_cons] at hnodup
      obtain ⟨hw_k, hw_u⟩ := hrem w List.mem_cons_self
      have hw_n : w < n := hw_k.trans hk_lt
      obtain ⟨it0, hit0, htr0⟩ := htr u k w hu_n hk_lt hw_n (by omega) (by omega) hw_u.symm
      have hit : it0 < d.length := hit0.trans_le hle_d
      have htr_d : Clause.SetEq (d[it0]'hit).clause (baseTransClause q u k w) := by
        rw [hpres it0 hit0]; exact htr0
      set ev := (ltLit q k w).1
      have hlit_kw : ltLit q k w = (edgeVar q w k, false) := by simp [ltLit, not_lt.2 hw_k.le]
      have hlit_wk : ltLit q w k = (edgeVar q w k, true) := by simp [ltLit, hw_k]
      have hev_eq : ev = edgeVar q w k := by simp [ev, hlit_kw]
      have hev_fst_wk : (ltLit q w k).1 = ev := by rw [hlit_wk, hev_eq]
      have hev_fst_kw : (ltLit q k w).1 = ev := rfl
      have hcur_has : (ev, false) ∈ (d[cur]'hcur).clause := by
        rw [hcl, hev_eq, ← hlit_kw]
        exact Or.inr (Or.inl ⟨w, List.mem_cons_self, rfl⟩)
      have hcur_no : (ev, true) ∉ (d[cur]'hcur).clause := by
        rw [hcl]
        rintro (h | ⟨w', hw', h⟩ | ⟨w', hw', h⟩)
        · have h1 := congrArg Prod.fst h
          have hf := ltLit_fst_inj hw_n hk_lt hk_lt hu_n (hev_fst_wk.trans h1)
          omega
        · have hw'_lt := (hrem w' hw').1
          have h1 := congrArg Prod.fst h
          have hf := ltLit_fst_inj hw_n hk_lt hk_lt (hw'_lt.trans hk_lt) (hev_fst_wk.trans h1)
          rcases hf with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · omega
          · subst h1'; rw [hlit_kw, hev_eq] at h; cases h
        · have hw'_lt := (hdone w' hw').1
          have h1 := congrArg Prod.fst h
          have hf := ltLit_fst_inj hw_n hk_lt hu_n (hw'_lt.trans hk_lt) (hev_fst_wk.trans h1)
          omega
      have htr_has : (ev, true) ∈ (d[it0]'hit).clause := by
        rw [htr_d]; simp [baseTransClause, hev_eq, hlit_wk]
      have htr_no : (ev, false) ∉ (d[it0]'hit).clause := by
        rw [htr_d]
        simp only [baseTransClause, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h)
        · have h1 := congrArg Prod.fst h
          have hf := ltLit_fst_inj hw_n hk_lt hk_lt hu_n (hev_fst_wk.trans h1)
          omega
        · rw [hlit_wk, hev_eq] at h; cases h
        · have h1 := congrArg Prod.fst h
          have hf := ltLit_fst_inj hw_n hk_lt hu_n hw_n (hev_fst_wk.trans h1)
          omega
      let r := resolveClause (d[it0]'hit).clause (d[cur]'hcur).clause ev
      have hres := isResolvent_resolveClause htr_has htr_no hcur_has hcur_no
      let d1 := d ++ [⟨r, .resolve it0 cur ev⟩]
      have hd1 := isResDAG_append_resolve hd hit hcur hres
      have hr_cl : ∀ l, l ∈ r ↔
          l = ltLit q k u ∨ (∃ w' ∈ ws, l = ltLit q k w') ∨
            (∃ w' ∈ w :: done, l = ltLit q u w') := by
        intro l
        rw [mem_resolveClause, htr_d, hcl]
        simp only [baseTransClause, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | ⟨w', rfl | hw', rfl⟩ | ⟨w', hw', rfl⟩, hne⟩)
          · exact Or.inl rfl
          · exact absurd (by rw [hlit_wk, hev_eq]) hne
          · exact Or.inr (Or.inr ⟨w, Or.inl rfl, rfl⟩)
          · exact Or.inl rfl
          · exact absurd (by rw [hlit_kw, hev_eq]) hne
          · exact Or.inr (Or.inl ⟨w', hw', rfl⟩)
          · exact Or.inr (Or.inr ⟨w', Or.inr hw', rfl⟩)
        · rintro (rfl | ⟨w', hw', rfl⟩ | ⟨w', rfl | hw', rfl⟩)
          · refine Or.inl ⟨Or.inl rfl, fun heq => ?_⟩
            have hf := ltLit_fst_inj hk_lt hu_n hw_n hk_lt
              ((congrArg Prod.fst heq).trans hev_fst_wk.symm)
            omega
          · refine Or.inr ⟨Or.inr (Or.inl ⟨w', Or.inr hw', rfl⟩), fun heq => ?_⟩
            have hw'_k := (hrem w' (List.mem_cons_of_mem _ hw')).1
            have hf := ltLit_fst_inj hk_lt (hw'_k.trans hk_lt) hw_n hk_lt
              ((congrArg Prod.fst heq).trans hev_fst_wk.symm)
            rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · exact hnodup.1 (h2 ▸ hw')
          · refine Or.inl ⟨Or.inr (Or.inr rfl), fun heq => ?_⟩
            have hf := ltLit_fst_inj hu_n hw_n hw_n hk_lt
              ((congrArg Prod.fst heq).trans hev_fst_wk.symm)
            omega
          · refine Or.inr ⟨Or.inr (Or.inr ⟨w', hw', rfl⟩), fun heq => ?_⟩
            have hw'_k := (hdone w' hw').1
            have hf := ltLit_fst_inj hu_n (hw'_k.trans hk_lt) hw_n hk_lt
              ((congrArg Prod.fst heq).trans hev_fst_wk.symm)
            omega
      have hle_d1 : dag.length ≤ d1.length := by simp [d1]; omega
      have hpres1 : ∀ p (hp : p < dag.length), d1[p]'(hp.trans_le hle_d1) = dag[p] := by
        intro p hp
        rw [List.getElem_append_left (hp.trans_le hle_d), hpres p hp]
      obtain ⟨d', cur', hlen_ge', hcur', hd', hlen', hpres', hcl'⟩ :=
        ih (w :: done) d1 d.length hnodup.2
          (fun w' hw' => hrem w' (List.mem_cons_of_mem _ hw'))
          (fun w' hw' => by
            rcases List.mem_cons.1 hw' with rfl | hw''
            · exact ⟨hw_k, hw_u⟩
            · exact hdone w' hw'')
          (fun w' hw' hmem => by
            rcases List.mem_cons.1 hmem with rfl | hmem'
            · exact hnodup.1 hw'
            · exact hdisj w' (List.mem_cons_of_mem _ hw') hmem')
          hd1 hle_d1 hpres1 (by simp [d1]) (by simpa [d1] using hr_cl)
      have hle_dd' : d.length ≤ d'.length := by simp [d1] at hlen_ge'; omega
      refine ⟨d', cur', hle_dd', hcur', hd', by simp [d1] at hlen' ⊢; omega, fun p hp => ?_,
        fun l => ?_⟩
      · rw [hpres' p (by simp [d1]; omega), List.getElem_append_left hp]
      · rw [hcl' l]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (rfl | ⟨w', hw', rfl⟩)
          · exact Or.inl rfl
          · rcases hw' with h1 | hEq | h2
            · exact Or.inr ⟨w', Or.inl (Or.inr h1), rfl⟩
            · exact Or.inr ⟨w', Or.inl (Or.inl hEq), rfl⟩
            · exact Or.inr ⟨w', Or.inr h2, rfl⟩
        · rintro (rfl | ⟨w', (hEq | h1) | h2, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨w', Or.inr (Or.inl hEq), rfl⟩
          · exact Or.inr ⟨w', Or.inl h1, rfl⟩
          · exact Or.inr ⟨w', Or.inr (Or.inr h2), rfl⟩
  obtain ⟨ipk, hipk, hcl_pk⟩ := hpk
  have hcl_init : ∀ l, l ∈ (dag[ipk]'hipk).clause ↔
      l = ltLit q k u ∨ (∃ w ∈ targets, l = ltLit q k w) ∨
        (∃ w ∈ ([] : List ℕ), l = ltLit q u w) := by
    intro l
    rw [hcl_pk]
    simp only [partialNoMax, targets, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · rintro ⟨w, ⟨hw, hwk⟩, rfl⟩
      by_cases hwu : w = u
      · subst hwu; exact Or.inl rfl
      · exact Or.inr ⟨w, ⟨by omega, hwu⟩, rfl⟩
    · rintro (rfl | ⟨w, ⟨hw, hwu⟩, rfl⟩)
      · exact ⟨u, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨w, ⟨by omega, by omega⟩, rfl⟩
  obtain ⟨d1, cur1, hlen_ge1, hcur1, hd1, hlen1, hpres1, hcl1⟩ :=
    hloop targets [] dag ipk (List.nodup_range.filter _)
      (fun w hw => by simpa [targets] using hw)
      (by simp) (by simp) hdag le_rfl (fun _ _ => rfl) hipk hcl_init
  obtain ⟨ipu, hipu, hcl_pu⟩ := hpu
  have hipu1 : ipu < d1.length := hipu.trans_le hlen_ge1
  have hcl_pu1 : Clause.SetEq (d1[ipu]'hipu1).clause (partialNoMax q (k + 1) u) := by
    rw [hpres1 ipu hipu]; exact hcl_pu
  have hlit_uk : ltLit q u k = (edgeVar q u k, true) := by simp [ltLit, hu_k]
  have hlit_ku : ltLit q k u = (edgeVar q u k, false) := by simp [ltLit, not_lt.2 hu_k.le]
  have hfst_uk : (ltLit q u k).1 = edgeVar q u k := by rw [hlit_uk]
  have hpu_has : (edgeVar q u k, true) ∈ (d1[ipu]'hipu1).clause := by
    rw [hcl_pu1, ← hlit_uk]
    exact List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 (by omega),
      decide_eq_true (by omega)⟩, rfl⟩
  have hpu_no : (edgeVar q u k, false) ∉ (d1[ipu]'hipu1).clause := by
    rw [hcl_pu1]
    simp only [partialNoMax, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    rintro ⟨w, ⟨hw, hwu⟩, heq⟩
    have hf := ltLit_fst_inj hu_n (by omega : w < n) hu_n hk_lt
      (by rw [congrArg Prod.fst heq, hfst_uk])
    rcases hf with ⟨-, rfl⟩ | ⟨h1, h2⟩
    · rw [hlit_uk] at heq; cases heq
    · exact hwu h2
  have hcur1_has : (edgeVar q u k, false) ∈ (d1[cur1]'hcur1).clause := by
    rw [hcl1, ← hlit_ku]; exact Or.inl rfl
  have hcur1_no : (edgeVar q u k, true) ∉ (d1[cur1]'hcur1).clause := by
    rw [hcl1]
    rintro (h | ⟨w, hw, h⟩)
    · rw [hlit_ku] at h; cases h
    · simp only [List.append_nil, targets, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      have hf := ltLit_fst_inj hu_n (hw.1.trans hk_lt) hu_n hk_lt
        (by rw [← congrArg Prod.fst h, hfst_uk])
      omega
  let rfin := resolveClause (d1[ipu]'hipu1).clause (d1[cur1]'hcur1).clause (edgeVar q u k)
  have hres_fin := isResolvent_resolveClause hpu_has hpu_no hcur1_has hcur1_no
  let d2 := d1 ++ [⟨rfin, .resolve ipu cur1 (edgeVar q u k)⟩]
  have hd2 := isResDAG_append_resolve hd1 hipu1 hcur1 hres_fin
  have hrfin_eq : Clause.SetEq rfin (partialNoMax q k u) := by
    intro l
    rw [mem_resolveClause, hcl_pu1, hcl1]
    simp only [partialNoMax, List.append_nil, targets, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro (⟨⟨w, ⟨hw, hwu⟩, rfl⟩, hne⟩ | ⟨rfl | ⟨w, ⟨hw, hwu⟩, rfl⟩, hne⟩)
      · have hwk : w ≠ k := fun h => by subst h; exact hne hlit_uk
        exact ⟨w, ⟨by omega, hwu⟩, rfl⟩
      · exact absurd hlit_ku hne
      · exact ⟨w, ⟨hw, hwu⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwu⟩, rfl⟩
      refine Or.inr ⟨Or.inr ⟨w, ⟨hw, hwu⟩, rfl⟩, fun heq => ?_⟩
      have hf := ltLit_fst_inj hu_n (hw.trans hk_lt) hu_n hk_lt
        (by rw [congrArg Prod.fst heq, hfst_uk])
      omega
  refine ⟨d2, by simp [d2]; omega, hd2, by simp [d2]; omega, fun p hp => ?_,
    d1.length, by simp [d2], by simpa [d2] using hrfin_eq⟩
  rw [List.getElem_append_left (hp.trans_le hlen_ge1), hpres1 p hp]

/-- **General resolution upper bound**: for every `q ≥ 1`, `spoiledGT q` admits a general
resolution refutation of size at most `4 * (27 * q) ^ 3 + 27 * q + 1`. -/
theorem exists_refutation_spoiledGT {q : ℕ} (hq : 1 ≤ q) :
    ∃ steps : List (ResStep ℕ),
      IsResRefutation (spoiledGT q) steps ∧
      steps.length ≤ 4 * (gtNumVerts q) ^ 3 + gtNumVerts q + 1 := by
  classical
  set n := gtNumVerts q
  have hn_pos : 0 < n := by simp [n, gtNumVerts]; omega
  obtain ⟨dagT, hdagT, hlenT, hhas_trans⟩ := build_baseTrans_dag q
  let initNM : List (ResStep ℕ) := (List.range n).map fun u => ⟨noMaxClause q u, .init⟩
  let dag0 := dagT ++ initNM
  have hdag0 : IsResDAG (spoiledGT q) dag0 := by
    intro k hk
    by_cases hkt : k < dagT.length
    · obtain ⟨_, hval⟩ := hdagT k hkt
      refine ⟨hk, ?_⟩
      rw [List.getElem_append_left hkt]
      cases hj : dagT[k].just with
      | init => simpa [hj] using hval
      | resolve i j x =>
        rw [hj] at hval; obtain ⟨hi, hjk, hres⟩ := hval
        refine ⟨hi, hjk, ?_⟩
        simpa [dag0, List.getElem_append_left (hi.trans hkt),
          List.getElem_append_left (hjk.trans hkt)] using hres
    · have hk_in : k - dagT.length < n := by simp [dag0, initNM] at hk; omega
      refine ⟨hk, ?_⟩
      simp only [dag0, List.getElem_append_right (Nat.le_of_not_lt hkt), initNM, List.getElem_map,
        List.getElem_range]
      exact ⟨noMaxClause q (k - dagT.length),
        List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hk_in, rfl⟩),
        Clause.SetEq.refl _⟩
  have helim : ∀ (step : ℕ), step ≤ n - 1 →
      ∃ dag : List (ResStep ℕ),
        IsResDAG (spoiledGT q) dag ∧
        dag.length ≤ dag0.length + step * (n * n) ∧
        (∀ a b c, a < n → b < n → c < n → a ≠ b → b ≠ c → a ≠ c →
          ∃ (idx : ℕ) (hidx : idx < dag.length),
            Clause.SetEq (dag[idx]'hidx).clause (baseTransClause q a b c)) ∧
        ∀ u < n - step, ∃ (idx : ℕ) (hidx : idx < dag.length),
          Clause.SetEq (dag[idx]'hidx).clause (partialNoMax q (n - step) u) := by
    intro step
    induction step with
    | zero =>
      intro _
      refine ⟨dag0, hdag0, by simp, ?_, ?_⟩
      · intro a b c ha hb hc hab hbc hac
        obtain ⟨idx, hidx, hcl⟩ := hhas_trans a b c ha hb hc hab hbc hac
        exact ⟨idx, by simp [dag0]; omega, by rwa [List.getElem_append_left hidx]⟩
      · intro u hu
        have hu' : u < n := by omega
        refine ⟨dagT.length + u, by simp [dag0, initNM]; omega, ?_⟩
        simp only [dag0, List.getElem_append_right (Nat.le_add_right dagT.length u),
          Nat.add_sub_cancel_left, initNM, List.getElem_map, List.getElem_range]
        simpa [partialNoMax, noMaxClause, n] using Clause.SetEq.refl (noMaxClause q u)
    | succ s ih =>
      intro hs_le
      obtain ⟨dag, hdag, hlen, htr, hnm⟩ := ih (by omega)
      set k := n - (s + 1)
      have hk_eq : n - s = k + 1 := by omega
      have hk_lt : k < n := by omega
      have hpk : ∃ (idx : ℕ) (hidx : idx < dag.length),
          Clause.SetEq (dag[idx]'hidx).clause (partialNoMax q (k + 1) k) := by
        rw [← hk_eq]; exact hnm k (by omega)
      have hinner : ∀ (cnt : ℕ), cnt ≤ k →
          ∃ (dag' : List (ResStep ℕ)) (hlen_ge : dag.length ≤ dag'.length),
            IsResDAG (spoiledGT q) dag' ∧
            dag'.length ≤ dag.length + cnt * k ∧
            (∀ p (hp : p < dag.length), dag'[p]'(hp.trans_le hlen_ge) = dag[p]) ∧
            ∀ u < cnt, ∃ (idx : ℕ) (hidx : idx < dag'.length),
              Clause.SetEq (dag'[idx]'hidx).clause (partialNoMax q k u) := by
        intro cnt
        induction cnt with
        | zero =>
          intro _
          exact ⟨dag, le_rfl, hdag, by simp, fun _ _ => rfl,
            fun u hu => absurd hu (Nat.not_lt_zero _)⟩
        | succ u ihu =>
          intro hu_le
          obtain ⟨d1, hle1, hd1, hlen1, hpres1, hdone1⟩ := ihu (by omega)
          have htr1 : ∀ a b c, a < n → b < n → c < n → a ≠ b → b ≠ c → a ≠ c →
              ∃ (idx : ℕ) (hidx : idx < d1.length),
                Clause.SetEq (d1[idx]'hidx).clause (baseTransClause q a b c) := by
            intro a b c ha hb hc hab hbc hac
            obtain ⟨idx, hidx, hcl⟩ := htr a b c ha hb hc hab hbc hac
            exact ⟨idx, hidx.trans_le hle1, by rwa [hpres1 idx hidx]⟩
          have hpu1 : ∃ (idx : ℕ) (hidx : idx < d1.length),
              Clause.SetEq (d1[idx]'hidx).clause (partialNoMax q (k + 1) u) := by
            obtain ⟨idx, hidx, hcl⟩ := hnm u (by omega)
            rw [hk_eq] at hcl
            exact ⟨idx, hidx.trans_le hle1, by rwa [hpres1 idx hidx]⟩
          have hpk1 : ∃ (idx : ℕ) (hidx : idx < d1.length),
              Clause.SetEq (d1[idx]'hidx).clause (partialNoMax q (k + 1) k) := by
            obtain ⟨idx, hidx, hcl⟩ := hpk
            exact ⟨idx, hidx.trans_le hle1, by rwa [hpres1 idx hidx]⟩
          obtain ⟨d2, hle2, hd2, hlen2, hpres2, idxu, hidxu, hclu⟩ :=
            stalmarck_elim_one hk_lt (by omega) hd1 htr1 hpu1 hpk1
          refine ⟨d2, hle1.trans hle2, hd2, ?_, fun p hp => ?_, fun u' hu' => ?_⟩
          · rw [Nat.succ_mul]; omega
          · rw [hpres2 p (hp.trans_le hle1), hpres1 p hp]
          · by_cases heq : u' = u
            · subst heq; exact ⟨idxu, hidxu, hclu⟩
            · obtain ⟨idx, hidx, hcl⟩ := hdone1 u' (by omega)
              exact ⟨idx, hidx.trans_le hle2, by rwa [hpres2 idx hidx]⟩
      obtain ⟨dag', hle', hdag', hlen', hpres', hnm'⟩ := hinner k le_rfl
      have hkk : k * k ≤ n * n := Nat.mul_le_mul hk_lt.le hk_lt.le
      refine ⟨dag', hdag', ?_, ?_, hnm'⟩
      · rw [Nat.succ_mul]; omega
      · intro a b c ha hb hc hab hbc hac
        obtain ⟨idx, hidx, hcl⟩ := htr a b c ha hb hc hab hbc hac
        exact ⟨idx, hidx.trans_le hle', by rwa [hpres' idx hidx]⟩
  obtain ⟨dagF, hdagF, hlenF, -, hnmF⟩ := helim (n - 1) le_rfl
  have h1 : n - (n - 1) = 1 := by omega
  obtain ⟨idx0, hidx0, hcl0⟩ := hnmF 0 (by omega)
  rw [h1] at hcl0
  have hnil0 : dagF[idx0].clause = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_
    have hm := (hcl0 l).1 hl
    simp [partialNoMax] at hm
  obtain ⟨steps, href, hlen_s, -, -⟩ := hdagF.dedup_refutation hidx0 hnil0
  refine ⟨steps, href, ?_⟩
  have hlenT' : dagT.length ≤ 3 * n ^ 3 := hlenT
  have hdag0_len : dag0.length ≤ 3 * n ^ 3 + n := by
    simp only [dag0, List.length_append, initNM, List.length_map, List.length_range]
    omega
  have hstep_b : (n - 1) * (n * n) ≤ n ^ 3 := by
    calc (n - 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
      _ = n ^ 3 := by ring
  omega

end Papers.arxiv_2402_15871
