module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Keehan, Arkadii Slinko, "A
   composition of Condorcet domains", arXiv:2412.09852, https://arxiv.org/abs/2412.09852v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09852.CondorcetProperties
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FinCases

/-!
# Finite Alternative Sets and Decidable Reflection on `Fin 3` and `Fin 4`

This module provides canonical finite alternative sets `Alt n` (`{1, ..., n}`), canonical
equivalences to `Fin n`, and computable reflection predicates (`PermTuple3`, `PermTuple4`) that
reduce membership, never-conditions, Condorcetness, maximality, ampleness, copiousness,
maximal width, Arrow single-peakedness, single-crossingness, and covering-graph adjacency on
`Fin 3` and `Fin 4` to fast decidable boolean computations.

## Main declarations

- `Alt`, `alt`, `altEquivFin`
- `PermTuple3`, `mkOrder3`, `allPermTuples3`, `domain3`, `satisfiesNever3Bool_iff`,
  `isCondorcet3Bool_iff`, `isMaximal3Bool_iff`
- `PermTuple4`, `mkOrder4`, `allPermTuples4`, `domain4`, `satisfiesNever4Bool_iff`,
  `isCondorcet4Bool_iff`, `isArrowSP4Bool_iff`, `isMaximal4Bool_iff`, `isAmple4Bool_iff`,
  `isCopious4Bool_iff`, `hasMaximalWidth4Bool_iff`, `isSingleCrossing_of_listBool`,
  `between4Bool_iff`, `coveringGraph_domain4_adj_iff`

## Source correspondence

Supports finite alternative computations and small-domain verification across
`NLjoins.tex` (`arXiv:2412.09852v1`).

## Formalization Notes

None (auxiliary finite reflection machinery).
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section AltSets

/-- Canonical `n`-alternative set `[n] = {1, ..., n}` as a subtype of `ℕ`. -/
abbrev Alt (n : ℕ) : Type := Finset.Icc 1 n

/-- Construct an element of `Alt n` from `k : ℕ` with `1 ≤ k` and `k ≤ n`. -/
@[expose] def alt (n k : ℕ) (hk1 : 1 ≤ k := by decide) (hkn : k ≤ n := by decide) : Alt n :=
  ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩⟩

/-- Canonical equivalence between `Alt n = {1, ..., n}` and `Fin n = {0, ..., n - 1}`. -/
@[expose] def altEquivFin (n : ℕ) : Alt n ≃ Fin n where
  toFun x := ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  invFun i := ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv x := by ext; dsimp; have hx := Finset.mem_Icc.mp x.2; omega
  right_inv i := by ext; simp

@[simp]
theorem altEquivFin_apply_val (n : ℕ) (x : Alt n) : (altEquivFin n x).1 = x.1 - 1 := rfl

@[simp]
theorem altEquivFin_symm_apply_val (n : ℕ) (i : Fin n) : ((altEquivFin n).symm i).1 = i.1 + 1 := rfl

end AltSets

section Perm3

/-- Pairwise-distinct check for three elements of `Fin 3`. -/
@[expose] def distinct3 (a b c : Fin 3) : Bool :=
  a != b && a != c && b != c

/-- An explicit ordered permutation of `Fin 3` (`a < b < c`). -/
@[ext]
structure PermTuple3 where
  /-- First (top) alternative. -/
  a : Fin 3
  /-- Second (middle) alternative. -/
  b : Fin 3
  /-- Third (bottom) alternative. -/
  c : Fin 3
  /-- Pairwise distinctness of the three entries. -/
  distinct : distinct3 a b c = true := by decide
  deriving DecidableEq

/-- Reconstruct the `LinearOrdering (Fin 3)` corresponding to `t : PermTuple3`. -/
@[expose] def pos3 (t : PermTuple3) (x : Fin 3) : Fin 3 :=
  if x = t.a then 0 else if x = t.b then 1 else 2

private theorem distinct3_ne {a b c : Fin 3} (h : distinct3 a b c = true) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [distinct3, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem cov3 (a b c y : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    y = a ∨ y = b ∨ y = c := by
  have hall : ∀ a b c y : Fin 3, a ≠ b → a ≠ c → b ≠ c → y = a ∨ y = b ∨ y = c := by decide
  exact hall a b c y hab hac hbc

/-- Canonical `Fin 3 ≃ Fin 3` putting `t.a ≺ t.b ≺ t.c`. -/
def permOfTuple3 (t : PermTuple3) : Fin 3 ≃ Fin 3 where
  toFun i := match i with | ⟨0, _⟩ => t.a | ⟨1, _⟩ => t.b | ⟨2, _⟩ => t.c
  invFun := pos3 t
  left_inv i := by
    obtain ⟨hab, hac, hbc⟩ := distinct3_ne t.distinct
    fin_cases i
    · simp [pos3]
    · simp [pos3, hab.symm]
    · simp [pos3, hac.symm, hbc.symm]
  right_inv y := by
    obtain ⟨hab, hac, hbc⟩ := distinct3_ne t.distinct
    rcases cov3 t.a t.b t.c y hab hac hbc with rfl | rfl | rfl
    · simp [pos3]
    · simp [pos3, hab.symm]
    · simp [pos3, hac.symm, hbc.symm]

/-- The `LinearOrdering (Fin 3)` corresponding to `t : PermTuple3`. -/
def mkOrder3 (t : PermTuple3) : LinearOrdering (Fin 3) :=
  LinearOrdering.ofEquiv (permOfTuple3 t)

@[simp]
theorem mkOrder3_lt_iff (t : PermTuple3) (x y : Fin 3) :
    (mkOrder3 t).lt x y ↔ pos3 t x < pos3 t y := by
  rw [mkOrder3, LinearOrdering.ofEquiv_lt]; rfl

/-- `mkOrder3` is injective. -/
theorem mkOrder3_injective : Function.Injective mkOrder3 := by
  intro t₁ t₂ h
  have he := LinearOrdering.ofEquiv_injective h
  have ha : t₁.a = t₂.a := by simpa [permOfTuple3] using congrFun (congrArg DFunLike.coe he) 0
  have hb : t₁.b = t₂.b := by simpa [permOfTuple3] using congrFun (congrArg DFunLike.coe he) 1
  have hc : t₁.c = t₂.c := by simpa [permOfTuple3] using congrFun (congrArg DFunLike.coe he) 2
  ext <;> simp [ha, hb, hc]

/-- Every `LinearOrdering (Fin 3)` arises as `mkOrder3 t`. -/
theorem exists_mkOrder3 (w : LinearOrdering (Fin 3)) :
    ∃ t : PermTuple3, mkOrder3 t = w := by
  let e := (LinearOrdering.equivFinEquiv (n := 3) (Fintype.card_fin 3)) w
  have hne : distinct3 (e 0) (e 1) (e 2) = true := by
    simp [distinct3, e.injective.ne_iff]
  refine ⟨⟨e 0, e 1, e 2, hne⟩, ?_⟩
  rw [mkOrder3]
  have heq : permOfTuple3 ⟨e 0, e 1, e 2, hne⟩ = e := by
    ext i; fin_cases i <;> rfl
  rw [heq, ← LinearOrdering.equivFinEquiv_symm_apply]
  exact (LinearOrdering.equivFinEquiv (n := 3) (Fintype.card_fin 3)).symm_apply_apply w

/-- Complete list of all 6 permutations of `Fin 3`. -/
@[expose] def allPermTuples3 : List PermTuple3 :=
  [ ⟨0, 1, 2, by decide⟩, ⟨0, 2, 1, by decide⟩, ⟨1, 0, 2, by decide⟩,
    ⟨1, 2, 0, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨2, 1, 0, by decide⟩ ]

/-- Every `PermTuple3` belongs to `allPermTuples3`. -/
theorem mem_allPermTuples3 (t : PermTuple3) : t ∈ allPermTuples3 := by
  rcases t with ⟨a, b, c, h⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd h (by decide) | simp [allPermTuples3]

/-- Domain on `Fin 3` generated by a list of `PermTuple3`. -/
def domain3 (L : List PermTuple3) : Set (LinearOrdering (Fin 3)) :=
  {w | ∃ t ∈ L, mkOrder3 t = w}

@[simp]
theorem mem_domain3_iff (L : List PermTuple3) (t : PermTuple3) :
    mkOrder3 t ∈ domain3 L ↔ t ∈ L := by
  refine ⟨?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
  rintro ⟨_, ht', heq⟩
  rw [← mkOrder3_injective heq]
  exact ht'

/-- Consing a tuple onto `L` inserts `mkOrder3 t` into `domain3 L`. -/
theorem domain3_cons (t : PermTuple3) (L : List PermTuple3) :
    domain3 (t :: L) = insert (mkOrder3 t) (domain3 L) := by
  ext w; simp only [domain3, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  exact ⟨fun ⟨t', h, heq⟩ ↦ h.elim (fun h1 ↦ Or.inl (heq ▸ h1 ▸ rfl))
      (fun h2 ↦ Or.inr ⟨t', h2, heq⟩),
    fun h ↦ h.elim (fun h1 ↦ ⟨t, Or.inl rfl, h1.symm⟩) (fun ⟨t', h2, heq⟩ ↦ ⟨t', Or.inr h2, heq⟩)⟩

/-- Boolean check for `AtTripleRank (mkOrder3 t) x a b c k`. -/
@[expose] def atRank3Bool (t : PermTuple3) (x a b c : Fin 3) : RankPos → Bool
  | .first => (x == a || x == b || x == c) &&
      [a, b, c].all fun y ↦ y == x || pos3 t x < pos3 t y
  | .second => (x == a || x == b || x == c) &&
      [a, b, c].any fun y ↦ [a, b, c].any fun z ↦
        y != x && z != x && y != z && pos3 t y < pos3 t x && pos3 t x < pos3 t z
  | .third => (x == a || x == b || x == c) &&
      [a, b, c].all fun y ↦ y == x || pos3 t y < pos3 t x

theorem atRank3Bool_iff (t : PermTuple3) (x a b c : Fin 3) (k : RankPos) :
    atRank3Bool t x a b c k = true ↔ AtTripleRank (mkOrder3 t) x a b c k := by
  have hmem : (x == a || x == b || x == c) = true ↔ x ∈ ({a, b, c} : Set (Fin 3)) := by
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  have hmemL : ∀ u, u ∈ [a, b, c] ↔ u ∈ ({a, b, c} : Set (Fin 3)) := fun u ↦ by
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have haux : ∀ P : Fin 3 → Prop,
      (∀ y ∈ ({a, b, c} : Set (Fin 3)), y = x ∨ P y) ↔
      ∀ y ∈ ({a, b, c} : Set (Fin 3)), y ≠ x → P y := fun P ↦
    ⟨fun h y hy hne ↦ (h y hy).resolve_left hne,
      fun h y hy ↦ by_cases Or.inl fun hne ↦ Or.inr (h y hy hne)⟩
  cases k with
  | first =>
      rw [atTripleRank_first_iff]
      simp only [atRank3Bool, Bool.and_eq_true, hmem, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq, hmemL, mkOrder3_lt_iff]
      exact and_congr_right fun _ ↦ haux _
  | second =>
      rw [atTripleRank_second_iff]
      simp only [atRank3Bool, Bool.and_eq_true, hmem, List.any_eq_true, bne_iff_ne,
        decide_eq_true_eq, hmemL, mkOrder3_lt_iff, and_assoc]
  | third =>
      rw [atTripleRank_third_iff]
      simp only [atRank3Bool, Bool.and_eq_true, hmem, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq, hmemL, mkOrder3_lt_iff]
      exact and_congr_right fun _ ↦ haux _

/-- Boolean check for `SatisfiesNever (domain3 L) x a b c k`. -/
@[expose] def satisfiesNever3Bool (L : List PermTuple3) (x a b c : Fin 3) (k : RankPos) : Bool :=
  L.all fun t ↦ !atRank3Bool t x a b c k

theorem satisfiesNever3Bool_iff (L : List PermTuple3) (x a b c : Fin 3) (k : RankPos) :
    satisfiesNever3Bool L x a b c k = true ↔ SatisfiesNever (domain3 L) x a b c k := by
  rw [satisfiesNever_def]
  simp only [satisfiesNever3Bool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, atRank3Bool_iff, domain3, Set.mem_ofPred_eq]
  exact ⟨fun h w ⟨t, ht, htw⟩ ↦ htw ▸ h t ht, fun h t ht ↦ h (mkOrder3 t) ⟨t, ht, rfl⟩⟩

/-- Boolean check for `IsCondorcet (domain3 L)`. -/
@[expose] def isCondorcet3Bool (L : List PermTuple3) : Bool :=
  [(0 : Fin 3), 1, 2].any fun x ↦
    [RankPos.first, .second, .third].any fun k ↦ satisfiesNever3Bool L x 0 1 2 k

theorem isCondorcet3Bool_iff (L : List PermTuple3) :
    isCondorcet3Bool L = true ↔ IsCondorcet (domain3 L) := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  have hset : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Set (Fin 3)) = {0, 1, 2} := by
    intro a b c hab hac hbc
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hcov := cov3 a b c u hab hac hbc
    fin_cases u <;> simp only [Fin.isValue] at hcov ⊢ <;> tauto
  simp only [isCondorcet3Bool, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    satisfiesNever3Bool_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, k, _, hsat⟩ a b c hab hac hbc
    have heq := hset a b c hab hac hbc
    rw [hasNeverCondition_def]
    refine ⟨x, ?_, k, ?_⟩
    · rw [heq]; rcases hx with rfl | rfl | rfl <;> simp
    · rw [satisfiesNever_congr_set _ _ heq]; exact hsat
  · intro h
    obtain ⟨x, hx, k, hsat⟩ := (hasNeverCondition_def _ _ _ _).mp
      (h 0 1 2 (by decide) (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    refine ⟨x, by rcases hx with rfl | rfl | rfl <;> simp, k, by cases k <;> simp, hsat⟩

/-- Boolean check for `IsMaximal (domain3 L)`. -/
@[expose] def isMaximal3Bool (L : List PermTuple3) : Bool :=
  isCondorcet3Bool L && allPermTuples3.all fun t ↦ L.any (· == t) || !isCondorcet3Bool (t :: L)

theorem isMaximal3Bool_iff (L : List PermTuple3) :
    isMaximal3Bool L = true ↔ IsMaximal (domain3 L) := by
  rw [isMaximal_def, ← isCondorcet3Bool_iff]
  simp only [isMaximal3Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, List.all_eq_true, List.any_eq_true, beq_iff_eq, exists_eq_right, ne_eq]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h t _ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := exists_mkOrder3 w
    rw [mem_domain3_iff]
    rw [← domain3_cons, ← isCondorcet3Bool_iff] at hw
    rcases h t (mem_allPermTuples3 t) with ht | hnc
    · exact ht
    · exact absurd hw hnc
  · by_cases ht : t ∈ L
    · exact Or.inl ht
    · right; intro hc
      rw [isCondorcet3Bool_iff, domain3_cons] at hc
      exact ht ((mem_domain3_iff L t).mp (h (mkOrder3 t) hc))

end Perm3

section Perm4

/-- Pairwise-distinct check for four elements of `Fin 4`. -/
@[expose] def distinct4 (a b c d : Fin 4) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

/-- An explicit ordered permutation of `Fin 4` (`a < b < c < d`). -/
@[ext]
structure PermTuple4 where
  /-- First (top) alternative. -/
  a : Fin 4
  /-- Second alternative. -/
  b : Fin 4
  /-- Third alternative. -/
  c : Fin 4
  /-- Fourth (bottom) alternative. -/
  d : Fin 4
  /-- Pairwise distinctness of the four entries. -/
  distinct : distinct4 a b c d = true := by decide
  deriving DecidableEq

/-- Reversal of a `PermTuple4`. -/
@[expose] def PermTuple4.rev (t : PermTuple4) : PermTuple4 where
  a := t.d; b := t.c; c := t.b; d := t.a
  distinct := by
    have h := t.distinct
    simp only [distinct4, Bool.and_eq_true, bne_iff_ne] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
    exact ⟨⟨⟨⟨⟨hcd.symm, hbd.symm⟩, had.symm⟩, hbc.symm⟩, hac.symm⟩, hab.symm⟩

/-- Rank position (`0..3`) of `x : Fin 4` in `t : PermTuple4`. -/
@[expose] def pos4 (t : PermTuple4) (x : Fin 4) : Fin 4 :=
  if x = t.a then 0 else if x = t.b then 1 else if x = t.c then 2 else 3

private theorem distinct4_ne {a b c d : Fin 4} (h : distinct4 a b c d = true) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [distinct4, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem cov4 (a b c d y : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : y = a ∨ y = b ∨ y = c ∨ y = d := by
  have hall : ∀ a b c d y : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      y = a ∨ y = b ∨ y = c ∨ y = d := by decide
  exact hall a b c d y hab hac had hbc hbd hcd

/-- Canonical `Fin 4 ≃ Fin 4` putting `t.a ≺ t.b ≺ t.c ≺ t.d`. -/
def permOfTuple4 (t : PermTuple4) : Fin 4 ≃ Fin 4 where
  toFun i :=
    match i with | ⟨0, _⟩ => t.a | ⟨1, _⟩ => t.b | ⟨2, _⟩ => t.c | ⟨3, _⟩ => t.d
  invFun := pos4 t
  left_inv i := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := distinct4_ne t.distinct
    fin_cases i
    · simp [pos4]
    · simp [pos4, hab.symm]
    · simp [pos4, hac.symm, hbc.symm]
    · simp [pos4, had.symm, hbd.symm, hcd.symm]
  right_inv y := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := distinct4_ne t.distinct
    rcases cov4 t.a t.b t.c t.d y hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl
    · simp [pos4]
    · simp [pos4, hab.symm]
    · simp [pos4, hac.symm, hbc.symm]
    · simp [pos4, had.symm, hbd.symm, hcd.symm]

/-- The `LinearOrdering (Fin 4)` corresponding to `t : PermTuple4`. -/
def mkOrder4 (t : PermTuple4) : LinearOrdering (Fin 4) :=
  LinearOrdering.ofEquiv (permOfTuple4 t)

@[simp]
theorem mkOrder4_lt_iff (t : PermTuple4) (x y : Fin 4) :
    (mkOrder4 t).lt x y ↔ pos4 t x < pos4 t y := by
  rw [mkOrder4, LinearOrdering.ofEquiv_lt]; rfl

/-- Reversing `mkOrder4 t` corresponds to reversing `t`. -/
theorem mkOrder4_rev (t : PermTuple4) :
    (mkOrder4 t).reverse = mkOrder4 t.rev := by
  ext x y
  simp only [LinearOrdering.reverse_lt, mkOrder4_lt_iff]
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := distinct4_ne t.distinct
  rcases cov4 t.a t.b t.c t.d x hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl <;>
  rcases cov4 t.a t.b t.c t.d y hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl <;>
  simp [pos4, PermTuple4.rev, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

/-- `mkOrder4` is injective. -/
theorem mkOrder4_injective : Function.Injective mkOrder4 := by
  intro t₁ t₂ h
  have he := LinearOrdering.ofEquiv_injective h
  have ha : t₁.a = t₂.a := by simpa [permOfTuple4] using congrFun (congrArg DFunLike.coe he) 0
  have hb : t₁.b = t₂.b := by simpa [permOfTuple4] using congrFun (congrArg DFunLike.coe he) 1
  have hc : t₁.c = t₂.c := by simpa [permOfTuple4] using congrFun (congrArg DFunLike.coe he) 2
  have hd : t₁.d = t₂.d := by simpa [permOfTuple4] using congrFun (congrArg DFunLike.coe he) 3
  ext <;> simp [ha, hb, hc, hd]

/-- Every `LinearOrdering (Fin 4)` arises as `mkOrder4 t`. -/
theorem exists_mkOrder4 (w : LinearOrdering (Fin 4)) :
    ∃ t : PermTuple4, mkOrder4 t = w := by
  let e := (LinearOrdering.equivFinEquiv (n := 4) (Fintype.card_fin 4)) w
  have hne : distinct4 (e 0) (e 1) (e 2) (e 3) = true := by
    simp [distinct4, e.injective.ne_iff]
  refine ⟨⟨e 0, e 1, e 2, e 3, hne⟩, ?_⟩
  rw [mkOrder4]
  have heq : permOfTuple4 ⟨e 0, e 1, e 2, e 3, hne⟩ = e := by
    ext i; fin_cases i <;> rfl
  rw [heq, ← LinearOrdering.equivFinEquiv_symm_apply]
  exact (LinearOrdering.equivFinEquiv (n := 4) (Fintype.card_fin 4)).symm_apply_apply w

/-- Complete list of all 24 permutations of `Fin 4`. -/
@[expose] def allPermTuples4 : List PermTuple4 :=
  (List.finRange 4).flatMap fun a ↦
    (List.finRange 4).flatMap fun b ↦
      (List.finRange 4).flatMap fun c ↦
        (List.finRange 4).filterMap fun d ↦
          if h : distinct4 a b c d = true then some ⟨a, b, c, d, h⟩ else none

/-- Every `PermTuple4` belongs to `allPermTuples4`. -/
theorem mem_allPermTuples4 (t : PermTuple4) : t ∈ allPermTuples4 := by
  rcases t with ⟨a, b, c, d, h⟩
  simp only [allPermTuples4, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨a, b, c, d, ?_⟩
  simp [h]

/-- Domain on `Fin 4` generated by a list of `PermTuple4`. -/
def domain4 (L : List PermTuple4) : Set (LinearOrdering (Fin 4)) :=
  {w | ∃ t ∈ L, mkOrder4 t = w}

@[simp]
theorem mem_domain4_iff (L : List PermTuple4) (t : PermTuple4) :
    mkOrder4 t ∈ domain4 L ↔ t ∈ L := by
  refine ⟨?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
  rintro ⟨_, ht', heq⟩
  rw [← mkOrder4_injective heq]
  exact ht'

/-- Consing a tuple onto `L` inserts `mkOrder4 t` into `domain4 L`. -/
theorem domain4_cons (t : PermTuple4) (L : List PermTuple4) :
    domain4 (t :: L) = insert (mkOrder4 t) (domain4 L) := by
  ext w; simp only [domain4, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  exact ⟨fun ⟨t', h, heq⟩ ↦ h.elim (fun h1 ↦ Or.inl (heq ▸ h1 ▸ rfl))
      (fun h2 ↦ Or.inr ⟨t', h2, heq⟩),
    fun h ↦ h.elim (fun h1 ↦ ⟨t, Or.inl rfl, h1.symm⟩) (fun ⟨t', h2, heq⟩ ↦ ⟨t', Or.inr h2, heq⟩)⟩

/-- Boolean check for `AtTripleRank (mkOrder4 t) x a b c k`. -/
@[expose] def atRank4Bool (t : PermTuple4) (x a b c : Fin 4) : RankPos → Bool
  | .first => (x == a || x == b || x == c) &&
      [a, b, c].all fun y ↦ y == x || pos4 t x < pos4 t y
  | .second => (x == a || x == b || x == c) &&
      [a, b, c].any fun y ↦ [a, b, c].any fun z ↦
        y != x && z != x && y != z && pos4 t y < pos4 t x && pos4 t x < pos4 t z
  | .third => (x == a || x == b || x == c) &&
      [a, b, c].all fun y ↦ y == x || pos4 t y < pos4 t x

theorem atRank4Bool_iff (t : PermTuple4) (x a b c : Fin 4) (k : RankPos) :
    atRank4Bool t x a b c k = true ↔ AtTripleRank (mkOrder4 t) x a b c k := by
  have hmem : (x == a || x == b || x == c) = true ↔ x ∈ ({a, b, c} : Set (Fin 4)) := by
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  have hmemL : ∀ u, u ∈ [a, b, c] ↔ u ∈ ({a, b, c} : Set (Fin 4)) := fun u ↦ by
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have haux : ∀ P : Fin 4 → Prop,
      (∀ y ∈ ({a, b, c} : Set (Fin 4)), y = x ∨ P y) ↔
      ∀ y ∈ ({a, b, c} : Set (Fin 4)), y ≠ x → P y := fun P ↦
    ⟨fun h y hy hne ↦ (h y hy).resolve_left hne,
      fun h y hy ↦ by_cases Or.inl fun hne ↦ Or.inr (h y hy hne)⟩
  cases k with
  | first =>
      rw [atTripleRank_first_iff]
      simp only [atRank4Bool, Bool.and_eq_true, hmem, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq, hmemL, mkOrder4_lt_iff]
      exact and_congr_right fun _ ↦ haux _
  | second =>
      rw [atTripleRank_second_iff]
      simp only [atRank4Bool, Bool.and_eq_true, hmem, List.any_eq_true, bne_iff_ne,
        decide_eq_true_eq, hmemL, mkOrder4_lt_iff, and_assoc]
  | third =>
      rw [atTripleRank_third_iff]
      simp only [atRank4Bool, Bool.and_eq_true, hmem, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq, hmemL, mkOrder4_lt_iff]
      exact and_congr_right fun _ ↦ haux _

/-- Boolean check for `SatisfiesNever (domain4 L) x a b c k`. -/
@[expose] def satisfiesNever4Bool (L : List PermTuple4) (x a b c : Fin 4) (k : RankPos) : Bool :=
  L.all fun t ↦ !atRank4Bool t x a b c k

theorem satisfiesNever4Bool_iff (L : List PermTuple4) (x a b c : Fin 4) (k : RankPos) :
    satisfiesNever4Bool L x a b c k = true ↔ SatisfiesNever (domain4 L) x a b c k := by
  rw [satisfiesNever_def]
  simp only [satisfiesNever4Bool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, atRank4Bool_iff, domain4, Set.mem_ofPred_eq]
  exact ⟨fun h w ⟨t, ht, htw⟩ ↦ htw ▸ h t ht, fun h t ht ↦ h (mkOrder4 t) ⟨t, ht, rfl⟩⟩

/-- The four canonical 3-element subsets of `Fin 4`. -/
@[expose] def triples4 : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

private theorem triple4_set_eq (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ tr ∈ triples4, ({a, b, c} : Set (Fin 4)) = {tr.1, tr.2.1, tr.2.2} := by
  have h : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (({a, b, c} : Finset (Fin 4)) = {0, 1, 2}) ∨
      (({a, b, c} : Finset (Fin 4)) = {0, 1, 3}) ∨
      (({a, b, c} : Finset (Fin 4)) = {0, 2, 3}) ∨
      (({a, b, c} : Finset (Fin 4)) = {1, 2, 3}) := by decide
  rcases h a b c hab hac hbc with hs | hs | hs | hs
  · refine ⟨(0, 1, 2), by simp [triples4], ?_⟩
    simpa using congrArg (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) hs
  · refine ⟨(0, 1, 3), by simp [triples4], ?_⟩
    simpa using congrArg (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) hs
  · refine ⟨(0, 2, 3), by simp [triples4], ?_⟩
    simpa using congrArg (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) hs
  · refine ⟨(1, 2, 3), by simp [triples4], ?_⟩
    simpa using congrArg (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) hs

/-- Boolean check for `IsCondorcet (domain4 L)`. -/
@[expose] def isCondorcet4Bool (L : List PermTuple4) : Bool :=
  triples4.all fun tr ↦
    [tr.1, tr.2.1, tr.2.2].any fun x ↦
      [RankPos.first, .second, .third].any fun k ↦
        satisfiesNever4Bool L x tr.1 tr.2.1 tr.2.2 k

theorem isCondorcet4Bool_iff (L : List PermTuple4) :
    isCondorcet4Bool L = true ↔ IsCondorcet (domain4 L) := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  simp only [isCondorcet4Bool, List.all_eq_true, List.any_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, satisfiesNever4Bool_iff]
  refine ⟨?_, ?_⟩
  · intro h a b c hab hac hbc
    obtain ⟨tr, htr, hset⟩ := triple4_set_eq a b c hab hac hbc
    obtain ⟨x, hx, k, _, hsat⟩ := h tr htr
    rw [hasNeverCondition_def]
    refine ⟨x, ?_, k, ?_⟩
    · rw [hset]; rcases hx with rfl | rfl | rfl <;> simp
    · rw [satisfiesNever_congr_set _ _ hset]; exact hsat
  · intro h tr htr
    have htr' : tr = (0, 1, 2) ∨ tr = (0, 1, 3) ∨ tr = (0, 2, 3) ∨ tr = (1, 2, 3) := by
      simpa [triples4] using htr
    have hne : tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 := by
      rcases htr' with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨x, hx, k, hsat⟩ := (hasNeverCondition_def _ _ _ _).mp
      (h tr.1 tr.2.1 tr.2.2 hne.1 hne.2.1 hne.2.2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    refine ⟨x, ?_, k, by cases k <;> simp, hsat⟩
    rcases hx with rfl | rfl | rfl <;> simp

/-- Boolean check for `IsArrowSinglePeaked (domain4 L)`. -/
@[expose] def isArrowSP4Bool (L : List PermTuple4) : Bool :=
  triples4.all fun tr ↦
    [tr.1, tr.2.1, tr.2.2].any fun x ↦ satisfiesNever4Bool L x tr.1 tr.2.1 tr.2.2 .third

theorem isArrowSP4Bool_iff (L : List PermTuple4) :
    isArrowSP4Bool L = true ↔ IsArrowSinglePeaked (domain4 L) := by
  rw [isArrowSinglePeaked_def]
  simp only [isArrowSP4Bool, List.all_eq_true, List.any_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, satisfiesNever4Bool_iff]
  refine ⟨?_, ?_⟩
  · intro h a b c hab hac hbc
    obtain ⟨tr, htr, hset⟩ := triple4_set_eq a b c hab hac hbc
    obtain ⟨x, hx, hsat⟩ := h tr htr
    refine ⟨x, ?_, ?_⟩
    · rw [hset]; rcases hx with rfl | rfl | rfl <;> simp
    · rw [satisfiesNever_congr_set _ _ hset]; exact hsat
  · intro h tr htr
    have htr' : tr = (0, 1, 2) ∨ tr = (0, 1, 3) ∨ tr = (0, 2, 3) ∨ tr = (1, 2, 3) := by
      simpa [triples4] using htr
    have hne : tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 := by
      rcases htr' with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨x, hx, hsat⟩ := h tr.1 tr.2.1 tr.2.2 hne.1 hne.2.1 hne.2.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    refine ⟨x, ?_, hsat⟩
    rcases hx with rfl | rfl | rfl <;> simp

/-- Boolean check for `IsMaximal (domain4 L)`. -/
@[expose] def isMaximal4Bool (L : List PermTuple4) : Bool :=
  isCondorcet4Bool L && allPermTuples4.all fun t ↦ L.any (· == t) || !isCondorcet4Bool (t :: L)

theorem isMaximal4Bool_iff (L : List PermTuple4) :
    isMaximal4Bool L = true ↔ IsMaximal (domain4 L) := by
  rw [isMaximal_def, ← isCondorcet4Bool_iff]
  simp only [isMaximal4Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, List.all_eq_true, List.any_eq_true, beq_iff_eq, exists_eq_right, ne_eq]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h t _ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := exists_mkOrder4 w
    rw [mem_domain4_iff]
    rw [← domain4_cons, ← isCondorcet4Bool_iff] at hw
    rcases h t (mem_allPermTuples4 t) with ht | hnc
    · exact ht
    · exact absurd hw hnc
  · by_cases ht : t ∈ L
    · exact Or.inl ht
    · right; intro hc
      rw [isCondorcet4Bool_iff, domain4_cons] at hc
      exact ht ((mem_domain4_iff L t).mp (h (mkOrder4 t) hc))

/-- Boolean check for `IsAmple (domain4 L)`. -/
@[expose] def isAmple4Bool (L : List PermTuple4) : Bool :=
  (List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦
    a == b || L.any fun t ↦ pos4 t a < pos4 t b

theorem isAmple4Bool_iff (L : List PermTuple4) :
    isAmple4Bool L = true ↔ IsAmple (domain4 L) := by
  rw [isAmple_def]
  simp only [isAmple4Bool, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun h a b hab ↦ ?_, fun h a b ↦ ?_⟩
  · rcases h a b with rfl | ⟨t, ht, hlt⟩
    · exact absurd rfl hab
    · exact ⟨mkOrder4 t, (mem_domain4_iff L t).mpr ht, (mkOrder4_lt_iff t a b).mpr hlt⟩
  · by_cases hab : a = b
    · exact Or.inl hab
    · obtain ⟨w, ⟨t, ht, rfl⟩, hlt⟩ := h a b hab
      exact Or.inr ⟨t, ht, (mkOrder4_lt_iff t a b).mp hlt⟩

/-- Pairwise comparison signature of `t` on `{a, b, c}`. -/
@[expose] def sig3 (a b c : Fin 4) (t : PermTuple4) : Bool × Bool × Bool :=
  (decide (pos4 t a < pos4 t b), decide (pos4 t a < pos4 t c), decide (pos4 t b < pos4 t c))

/-- Boolean check for `IsCopious (domain4 L)`. -/
@[expose] def isCopious4Bool (L : List PermTuple4) : Bool :=
  triples4.all fun tr ↦ (L.map (sig3 tr.1 tr.2.1 tr.2.2)).dedup.length == 4

private theorem encard_restrictSet_triple_domain4 (L : List PermTuple4) (a b c : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (restrictSet ({a, b, c} : Set (Fin 4)) (domain4 L)).encard =
      ((L.map (sig3 a b c)).dedup.length : ℕ∞) := by
  classical
  let S : Set (Fin 4) := {a, b, c}
  let f : LinearOrdering S → Bool × Bool × Bool := fun u ↦
    (decide (u.lt ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩),
     decide (u.lt ⟨a, by simp [S]⟩ ⟨c, by simp [S]⟩),
     decide (u.lt ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩))
  have hf : Function.Injective f := by
    intro u v heq
    have h1 : u.lt ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩ ↔
        v.lt ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩ := by
      have hp := congrArg (fun p ↦ p.1 = true) heq
      simpa only [f, decide_eq_true_eq, eq_iff_iff] using hp
    have h2 : u.lt ⟨a, by simp [S]⟩ ⟨c, by simp [S]⟩ ↔
        v.lt ⟨a, by simp [S]⟩ ⟨c, by simp [S]⟩ := by
      have hp := congrArg (fun p ↦ p.2.1 = true) heq
      simpa only [f, decide_eq_true_eq, eq_iff_iff] using hp
    have h3 : u.lt ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ ↔
        v.lt ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ := by
      have hp := congrArg (fun p ↦ p.2.2 = true) heq
      simpa only [f, decide_eq_true_eq, eq_iff_iff] using hp
    have hba : u.lt ⟨b, by simp [S]⟩ ⟨a, by simp [S]⟩ ↔
        v.lt ⟨b, by simp [S]⟩ ⟨a, by simp [S]⟩ :=
      (u.lt_iff_not_lt_of_ne (mt (congrArg Subtype.val) hab.symm)).trans
        ((not_congr h1).trans (v.lt_iff_not_lt_of_ne (mt (congrArg Subtype.val) hab.symm)).symm)
    have hca : u.lt ⟨c, by simp [S]⟩ ⟨a, by simp [S]⟩ ↔
        v.lt ⟨c, by simp [S]⟩ ⟨a, by simp [S]⟩ :=
      (u.lt_iff_not_lt_of_ne (mt (congrArg Subtype.val) hac.symm)).trans
        ((not_congr h2).trans (v.lt_iff_not_lt_of_ne (mt (congrArg Subtype.val) hac.symm)).symm)
    have hcb : u.lt ⟨c, by simp [S]⟩ ⟨b, by simp [S]⟩ ↔
        v.lt ⟨c, by simp [S]⟩ ⟨b, by simp [S]⟩ :=
      (u.lt_iff_not_lt_of_ne (mt (congrArg Subtype.val) hbc.symm)).trans
        ((not_congr h3).trans (v.lt_iff_not_lt_of_ne (mt (congrArg Subtype.val) hbc.symm)).symm)
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact iff_of_false (u.irrefl _) (v.irrefl _)
    · exact h1
    · exact h2
    · exact hba
    · exact iff_of_false (u.irrefl _) (v.irrefl _)
    · exact h3
    · exact hca
    · exact hcb
    · exact iff_of_false (u.irrefl _) (v.irrefl _)
  have hf_eq : ∀ t : PermTuple4, f ((mkOrder4 t).restrict S) = sig3 a b c t := fun t ↦ by
    simp [f, sig3, LinearOrdering.restrict_lt, mkOrder4_lt_iff]
  have himg : f '' restrictSet S (domain4 L) =
      (((L.map (sig3 a b c)).dedup.toFinset : Finset _) : Set (Bool × Bool × Bool)) := by
    ext p
    simp only [Set.mem_image, mem_restrictSet, domain4, Set.mem_ofPred_eq,
      Finset.mem_coe, List.mem_toFinset, List.mem_dedup, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, (hf_eq t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(mkOrder4 t).restrict S, ⟨mkOrder4 t, ⟨t, ht, rfl⟩, rfl⟩, hf_eq t⟩
  rw [← hf.encard_image, himg, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem isCopious4Bool_iff (L : List PermTuple4) :
    isCopious4Bool L = true ↔ IsCopious (domain4 L) := by
  rw [isCopious_def]
  simp only [isCopious4Bool, List.all_eq_true, beq_iff_eq]
  refine ⟨fun h a b c hab hac hbc ↦ ?_, fun h tr htr ↦ ?_⟩
  · obtain ⟨tr, htr, hset⟩ := triple4_set_eq a b c hab hac hbc
    have htr' : tr = (0, 1, 2) ∨ tr = (0, 1, 3) ∨ tr = (0, 2, 3) ∨ tr = (1, 2, 3) := by
      simpa [triples4] using htr
    have htr_ne : tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 := by
      rcases htr' with rfl | rfl | rfl | rfl <;> decide
    have hc : (restrictSet ({tr.1, tr.2.1, tr.2.2} : Set (Fin 4)) (domain4 L)).encard = 4 := by
      rw [encard_restrictSet_triple_domain4 L tr.1 tr.2.1 tr.2.2 htr_ne.1 htr_ne.2.1 htr_ne.2.2,
        h tr htr]; rfl
    let e : ({a, b, c} : Set (Fin 4)) ≃ ({tr.1, tr.2.1, tr.2.2} : Set (Fin 4)) :=
      ⟨fun x ↦ ⟨x.1, hset ▸ x.2⟩, fun x ↦ ⟨x.1, hset.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have himg : LinearOrdering.map e '' restrictSet ({a, b, c} : Set (Fin 4)) (domain4 L) =
        restrictSet ({tr.1, tr.2.1, tr.2.2} : Set (Fin 4)) (domain4 L) := by
      ext u; simp only [Set.mem_image, mem_restrictSet]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, by ext ⟨p, _⟩ ⟨q, _⟩; simp [e]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.restrict _, ⟨w, hw, rfl⟩, by ext ⟨p, _⟩ ⟨q, _⟩; simp [e]⟩
    rw [← (LinearOrdering.map_injective e).encard_image, himg, hc]
  · have htr' : tr = (0, 1, 2) ∨ tr = (0, 1, 3) ∨ tr = (0, 2, 3) ∨ tr = (1, 2, 3) := by
      simpa [triples4] using htr
    have htr_ne : tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 := by
      rcases htr' with rfl | rfl | rfl | rfl <;> decide
    have hc := h tr.1 tr.2.1 tr.2.2 htr_ne.1 htr_ne.2.1 htr_ne.2.2
    rw [encard_restrictSet_triple_domain4 L tr.1 tr.2.1 tr.2.2 htr_ne.1 htr_ne.2.1 htr_ne.2.2] at hc
    exact Nat.cast_injective hc

/-- Boolean check for `HasMaximalWidth (domain4 L)`. -/
@[expose] def hasMaximalWidth4Bool (L : List PermTuple4) : Bool :=
  L.any fun t ↦ L.any (· == t.rev)

theorem hasMaximalWidth4Bool_iff (L : List PermTuple4) :
    hasMaximalWidth4Bool L = true ↔ HasMaximalWidth (domain4 L) := by
  rw [hasMaximalWidth_def]
  simp only [hasMaximalWidth4Bool, List.any_eq_true, beq_iff_eq, exists_eq_right]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, hrev⟩
    exact ⟨mkOrder4 t, (mem_domain4_iff L t).mpr ht,
      by rw [mkOrder4_rev]; exact (mem_domain4_iff L t.rev).mpr hrev⟩
  · rintro ⟨w, ⟨t, ht, rfl⟩, hwrev⟩
    rw [mkOrder4_rev, mem_domain4_iff] at hwrev
    exact ⟨t, ht, hwrev⟩

/-- Check that `L` itself (as a `List PermTuple4`) is single-crossing in list order. -/
@[expose] def isSingleCrossingListBool (L : List PermTuple4) : Bool :=
  (List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦
    a == b || L.zipIdx.all fun (u, iu) ↦ L.zipIdx.all fun (v, iv) ↦ L.zipIdx.all fun (w, iw) ↦
      !(iu < iv && iv < iw) ||
        (decide (pos4 u a < pos4 u b) != decide (pos4 w a < pos4 w b)) ||
        (decide (pos4 u a < pos4 u b) == decide (pos4 v a < pos4 v b))

/-- If `isSingleCrossingListBool L = true`, then `domain4 L` is single-crossing. -/
theorem isSingleCrossing_of_listBool {L : List PermTuple4}
    (h : isSingleCrossingListBool L = true) : IsSingleCrossing (domain4 L) := by
  rw [isSingleCrossing_def]
  have hinj : Function.Injective (fun x : domain4 L ↦
      L.idxOf (Classical.choose (x.2 : ∃ t ∈ L, mkOrder4 t = x.1))) := by
    intro x y heq
    have hx := Classical.choose_spec x.2
    have hy := Classical.choose_spec y.2
    have hopt : some (Classical.choose x.2) = some (Classical.choose y.2) :=
      (List.getElem?_idxOf hx.1).symm.trans
        ((congrArg (L[·]?) heq).trans (List.getElem?_idxOf hy.1))
    ext1; rw [← hx.2, ← hy.2, Option.some.inj hopt]
  let r : LinearOrdering (domain4 L) :=
    { toLT := ⟨fun x y ↦
        L.idxOf (Classical.choose x.2) < L.idxOf (Classical.choose y.2)⟩
      isStrictTotalOrder := by
        exact InvImage.isStrictTotalOrder (r := (· < · : ℕ → ℕ → Prop)) hinj }
  refine ⟨r, fun a b hab u v w huv hvw hequw ↦ ?_⟩
  have hmem_zip : ∀ {t : PermTuple4}, t ∈ L → (t, L.idxOf t) ∈ L.zipIdx := by
    intro t ht
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_idxOf ht]
  let tu := Classical.choose u.2
  let tv := Classical.choose v.2
  let tw := Classical.choose w.2
  have htu : tu ∈ L ∧ mkOrder4 tu = u.1 := Classical.choose_spec u.2
  have htv : tv ∈ L ∧ mkOrder4 tv = v.1 := Classical.choose_spec v.2
  have htw : tw ∈ L ∧ mkOrder4 tw = w.1 := Classical.choose_spec w.2
  simp only [isSingleCrossingListBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at h
  have hsc := (h a b).resolve_left hab
    (tu, L.idxOf tu) (hmem_zip htu.1)
    (tv, L.idxOf tv) (hmem_zip htv.1)
    (tw, L.idxOf tw) (hmem_zip htw.1)
  have hlt1 : L.idxOf tu < L.idxOf tv := huv
  have hlt2 : L.idxOf tv < L.idxOf tw := hvw
  have heq' : (pos4 tu a < pos4 tu b) ↔ (pos4 tw a < pos4 tw b) := by
    simpa [← htu.2, ← htw.2] using hequw
  have heq_dec : decide (pos4 tu a < pos4 tu b) = decide (pos4 tw a < pos4 tw b) :=
    decide_eq_decide.mpr heq'
  rcases hsc with (hidx | hdiff) | heq2
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hidx
    rcases hidx with h1 | h2
    · exact absurd hlt1 (not_lt.mpr h1)
    · exact absurd hlt2 (not_lt.mpr h2)
  · exact absurd heq_dec hdiff
  · simpa [← htu.2, ← htv.2, ← eq_iff_iff, decide_eq_decide] using heq2

/-- Boolean check for `IsBetween (mkOrder4 tu) (mkOrder4 tw) (mkOrder4 tv)`. -/
@[expose] def between4Bool (tu tw tv : PermTuple4) : Bool :=
  (List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦
    (decide (pos4 tu a < pos4 tu b) != decide (pos4 tv a < pos4 tv b)) ||
      (decide (pos4 tu a < pos4 tu b) == decide (pos4 tw a < pos4 tw b))

theorem between4Bool_iff (tu tw tv : PermTuple4) :
    between4Bool tu tw tv = true ↔ IsBetween (mkOrder4 tu) (mkOrder4 tw) (mkOrder4 tv) := by
  rw [isBetween_def]
  simp [between4Bool, or_iff_not_imp_left]

/-- Boolean check for adjacency in `coveringGraph (domain4 L)`. -/
@[expose] def edge4Bool (L : List PermTuple4) (tu tv : PermTuple4) : Bool :=
  tu != tv && L.all fun tw ↦ tw == tu || tw == tv || !between4Bool tu tw tv

theorem coveringGraph_domain4_adj_iff (L : List PermTuple4) {tu tv : PermTuple4}
    (hu : tu ∈ L) (hv : tv ∈ L) :
    (coveringGraph (domain4 L)).Adj ⟨mkOrder4 tu, (mem_domain4_iff L tu).mpr hu⟩
      ⟨mkOrder4 tv, (mem_domain4_iff L tv).mpr hv⟩ ↔ edge4Bool L tu tv = true := by
  rw [coveringGraph_adj_iff]
  simp only [edge4Bool, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, between4Bool_iff, Subtype.ext_iff,
    mkOrder4_injective.eq_iff]
  refine and_congr_right fun _ ↦ ⟨fun h tw htw ↦ ?_, fun h w hw ↦ ?_⟩
  · have := h ⟨mkOrder4 tw, (mem_domain4_iff L tw).mpr htw⟩
    by_cases heq1 : tw = tu
    · exact Or.inl (Or.inl heq1)
    · by_cases heq2 : tw = tv
      · exact Or.inl (Or.inr heq2)
      · exact Or.inr fun hbet ↦ by
          rcases this hbet with h1 | h2
          · exact heq1 (mkOrder4_injective h1)
          · exact heq2 (mkOrder4_injective h2)
  · obtain ⟨tw, htw, hweq⟩ := w.2
    rcases h tw htw with (rfl | rfl) | hnot
    · exact Or.inl hweq.symm
    · exact Or.inr hweq.symm
    · exact absurd (hweq ▸ hw) hnot

end Perm4

end Papers.arxiv_2412_09852

end
