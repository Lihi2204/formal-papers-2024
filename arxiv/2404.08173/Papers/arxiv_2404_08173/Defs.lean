module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "Anarchy in the APSP:
   Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall", arXiv:2404.08173,
   https://arxiv.org/abs/2404.08173, DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import CslibFrontier.Algorithms.ShortestPaths.Walk
public import CslibFrontier.Foundations.Algebra.Tropical
public import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Path Realization, and Floyd–Warshall KIJ Foundations

This module formalizes the foundational definitions and Section 2–3 preliminaries of Jaehyun Koo,
*Anarchy in the APSP: Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall*
(`arXiv:2404.08173`), building directly on the tropical shortest-path framework in
`CslibFrontier.Algorithms.ShortestPaths` (`MinTropical`, `walkWeight`, `NoNegCycle`,
`IsShortestDistances`, `withOneDiag`, `fwStep`).

## Main definitions

* `NoAdjBoth`: predicate stating no two consecutive elements of a list both satisfy `P`.
* `IsIncreasingPath`, `IsDecreasingPath`, `IsValleyPath`, `IsProperPath`: path shape
  characterizations (Definitions 2.4–2.7, `def:Pinc`, `def:Pdec`, `def:Pvalley`, `def:Pproper`).
* `IsProperIncPath`, `IsDecProperPath`, `IsIjkPattern`: the two structural patterns of Theorem 3.1
  (`thm:main`).
* `Realized`: path realization by a sequence of relaxation triples (Definition 2.1, `def:realize`).
* `relaxEntry`, `runSeq`, `kijSeq`, `kijSeqPrefix`, `ijkSeq`, `kijMatrix`, `ijkMatrix`,
  `IsIncorrectApsp`: Algorithms 1 and 2 (`alg:kij`, `alg:ijk`) and the `Incorrect-APSP` problem.

## Main results

* `runSeq_le_walkWeight_of_realized` and `exists_realized_walk_of_runSeq`: exact walk
  characterization of sequential triple relaxations under `NoNegCycle`.
* `realized_kijSeqPrefix_iff`: Floyd's key lemma (Lemma 3.3, `lem:floydwarshall`).
* `kijMatrix_isGLB_realized` and `isShortestDistances_kijMatrix`: Corollary 2.2 (`def:obvrel_kij`)
  and equivalence of sequential KIJ execution with `IsShortestDistances`.
* `exists_nodup_proper`, `exists_nodup_properInc`, `exists_nodup_decProper`: cycle removal
  preserving proper, proper-then-increasing, and decreasing-then-proper walk shapes.
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_2404_08173

private theorem getLast?_cons_eq_some_getLastD {α : Type*} (a : α) (l : List α) :
    (a :: l).getLast? = some (l.getLastD a) := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [List.getLast?_cons_cons, List.getLastD_cons]
    exact ih b

/-! ### Consecutive-pair avoidance (`NoAdjBoth`) -/

/-- `NoAdjBoth P xs` states that no two adjacent elements of `xs` both satisfy `P`. -/
@[expose] def NoAdjBoth {α : Type*} (P : α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬(P a ∧ P b) ∧ NoAdjBoth P (b :: t)

@[simp] theorem noAdjBoth_nil {α : Type*} (P : α → Prop) : NoAdjBoth P [] := trivial

@[simp] theorem noAdjBoth_singleton {α : Type*} (P : α → Prop) (a : α) : NoAdjBoth P [a] := trivial

theorem noAdjBoth_cons_cons {α : Type*} (P : α → Prop) (a b : α) (t : List α) :
    NoAdjBoth P (a :: b :: t) ↔ ¬(P a ∧ P b) ∧ NoAdjBoth P (b :: t) := Iff.rfl

/-- Strengthening the forbidden predicate preserves `NoAdjBoth`. -/
theorem NoAdjBoth.mono {α : Type*} {P Q : α → Prop} (hQP : ∀ x, Q x → P x) :
    ∀ {xs : List α}, NoAdjBoth P xs → NoAdjBoth Q xs
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hab, hrest⟩ =>
    ⟨fun ⟨ha, hb⟩ => hab ⟨hQP _ ha, hQP _ hb⟩, NoAdjBoth.mono hQP hrest⟩

/-- If no element of `xs` satisfies `P`, then `NoAdjBoth P xs` holds. -/
theorem noAdjBoth_of_forall_not {α : Type*} {P : α → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ¬P x) → NoAdjBoth P xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: _ :: _, h =>
    ⟨fun ⟨ha, _⟩ => h a List.mem_cons_self ha,
      noAdjBoth_of_forall_not fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- Tail of a `NoAdjBoth` list satisfies `NoAdjBoth`. -/
theorem NoAdjBoth.tail {α : Type*} {P : α → Prop} :
    ∀ {a : α} {t : List α}, NoAdjBoth P (a :: t) → NoAdjBoth P t
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

/-- Splitting and joining `NoAdjBoth` across list concatenation. -/
theorem noAdjBoth_append {α : Type*} {P : α → Prop} :
    ∀ {xs ys : List α}, NoAdjBoth P (xs ++ ys) ↔
      NoAdjBoth P xs ∧ NoAdjBoth P ys ∧
        (∀ a b, xs.getLast? = some a → ys.head? = some b → ¬(P a ∧ P b))
  | [], ys => by simp
  | [a], [] => by simp
  | [a], b :: t => by
    simp only [List.singleton_append, noAdjBoth_cons_cons, noAdjBoth_singleton, true_and,
      List.getLast?_singleton, List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun x y hx hy => hx ▸ hy ▸ h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2 a b rfl rfl, h1⟩
  | a :: b :: xs, ys => by
    rw [List.cons_append, List.cons_append, noAdjBoth_cons_cons, noAdjBoth_cons_cons,
      List.getLast?_cons_cons]
    have ih := noAdjBoth_append (P := P) (xs := b :: xs) (ys := ys)
    rw [List.cons_append] at ih
    rw [ih]
    tauto

/-- Reversing a list preserves `NoAdjBoth`. -/
theorem noAdjBoth_reverse {α : Type*} {P : α → Prop} :
    ∀ (xs : List α), NoAdjBoth P xs.reverse ↔ NoAdjBoth P xs
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    rw [List.reverse_cons, noAdjBoth_append, noAdjBoth_reverse (b :: t), noAdjBoth_cons_cons]
    have hlast : (b :: t).reverse.getLast? = some b := by
      rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    simp only [hlast, List.head?_cons, Option.some.injEq, noAdjBoth_singleton, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun ⟨ha, hb⟩ => h2 b a rfl rfl ⟨hb, ha⟩, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun x y hx hy ⟨hxP, hyP⟩ => ?_⟩
      subst hx; subst hy
      exact h1 ⟨hyP, hxP⟩

/-- A prefix of a `NoAdjBoth` list satisfies `NoAdjBoth`. -/
theorem NoAdjBoth.prefix {α : Type*} {P : α → Prop} {xs ys : List α}
    (h : NoAdjBoth P (xs ++ ys)) : NoAdjBoth P xs :=
  (noAdjBoth_append.mp h).1

/-- A suffix of a `NoAdjBoth` list satisfies `NoAdjBoth`. -/
theorem NoAdjBoth.suffix {α : Type*} {P : α → Prop} {xs ys : List α}
    (h : NoAdjBoth P (xs ++ ys)) : NoAdjBoth P ys :=
  (noAdjBoth_append.mp h).2.1

/-- `NoAdjBoth` passes to `dropLast`. -/
theorem NoAdjBoth.dropLast {α : Type*} {P : α → Prop} {xs : List α}
    (h : NoAdjBoth P xs) : NoAdjBoth P xs.dropLast := by
  rcases xs.eq_nil_or_concat with rfl | ⟨ys, a, rfl⟩
  · simp
  · rw [List.concat_eq_append] at h ⊢
    rw [List.dropLast_concat]
    exact h.prefix

/-- If `NoAdjBoth P xs` and every element of `xs` satisfies `P`, then `xs.length ≤ 1`. -/
theorem NoAdjBoth.length_le_one_of_forall {α : Type*} {P : α → Prop} :
    ∀ {xs : List α}, NoAdjBoth P xs → (∀ x ∈ xs, P x) → xs.length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | [_], _, _ => le_rfl
  | a :: b :: _, ⟨hab, _⟩, hall =>
    absurd ⟨hall a List.mem_cons_self, hall b (List.mem_cons_of_mem _ List.mem_cons_self)⟩ hab

/-! ### Path shape definitions (Definitions 2.4–2.7) -/

/-- A path `p₀ :: l` is **increasing** if every consecutive step strictly increases
(Definition 2.4, `def:Pinc`; vacuously true for the 0-edge path `l = []`). -/
@[expose] def IsIncreasingPath {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  (p₀ :: l).IsChain (· < ·)

/-- A path `p₀ :: l` is **decreasing** if every consecutive step strictly decreases
(Definition 2.5, `def:Pdec`; vacuously true for the 0-edge path `l = []`). -/
@[expose] def IsDecreasingPath {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  (p₀ :: l).IsChain (· > ·)

/-- A path `p₀ :: l` is **valley** if every interior vertex is at most `min p₀ p_k`
(Definition 2.6, `def:Pvalley`). -/
@[expose] def IsValleyPath {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  ∀ v ∈ l.dropLast, v ≤ min p₀ (l.getLastD p₀)

/-- A path `p₀ :: l` is **proper** if no two consecutive interior vertices are both strictly
greater than `min p₀ p_k` (Definition 2.7, `def:Pproper`). -/
@[expose] def IsProperPath {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  NoAdjBoth (fun v => min p₀ (l.getLastD p₀) < v) l.dropLast

/-- First pattern of Theorem 3.1 (`thm:main`): `p₀ :: l` splits at an index `x` with `p_x ≥ p₀`
into a proper prefix and an increasing suffix. -/
@[expose] def IsProperIncPath {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  ∃ l₁ l₂ : List (Fin n),
    l = l₁ ++ l₂ ∧ IsProperPath p₀ l₁ ∧ IsIncreasingPath (l₁.getLastD p₀) l₂ ∧
      p₀ ≤ l₁.getLastD p₀

/-- Second pattern of Theorem 3.1 (`thm:main`): `p₀ :: l` splits at an index `x` with `p_x ≥ p_k`
into a decreasing prefix and a proper suffix. -/
@[expose] def IsDecProperPath {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  ∃ l₁ l₂ : List (Fin n),
    l = l₁ ++ l₂ ∧ IsDecreasingPath p₀ l₁ ∧ IsProperPath (l₁.getLastD p₀) l₂ ∧
      l.getLastD p₀ ≤ l₁.getLastD p₀

/-- The combined characterization of Theorem 3.1 (`thm:main`) for a nonempty path `p₀ :: l`. -/
@[expose] def IsIjkPattern {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) : Prop :=
  (p₀ < l.getLastD p₀ ∧ IsProperIncPath p₀ l) ∨
  (l.getLastD p₀ < p₀ ∧ IsDecProperPath p₀ l)

/-! ### Path reversal -/

/-- Starting vertex of the reversed path `rev(p₀ :: l)`. -/
@[expose] def revStart {α : Type*} (p₀ : α) (l : List α) : α :=
  l.getLastD p₀

/-- Tail of the reversed path `rev(p₀ :: l)`, satisfying
`revStart p₀ l :: revTail p₀ l = (p₀ :: l).reverse`. -/
@[expose] def revTail {α : Type*} (p₀ : α) (l : List α) : List α :=
  (p₀ :: l).reverse.tail

theorem revStart_cons_revTail {α : Type*} (p₀ : α) (l : List α) :
    revStart p₀ l :: revTail p₀ l = (p₀ :: l).reverse := by
  induction l generalizing p₀ with
  | nil => rfl
  | cons a t ih =>
    have hih := ih a
    simp only [revStart, revTail, List.getLastD_cons, List.reverse_cons] at hih ⊢
    rw [← hih, List.cons_append, List.tail_cons]

theorem revTail_getLastD {α : Type*} (p₀ : α) (l : List α) :
    (revTail p₀ l).getLastD (revStart p₀ l) = p₀ := by
  have h := congrArg List.getLast? (revStart_cons_revTail p₀ l)
  rw [getLast?_cons_eq_some_getLastD, List.reverse_cons,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
  simpa using h

theorem revTail_dropLast {α : Type*} (p₀ : α) (l : List α) :
    (revTail p₀ l).dropLast = l.dropLast.reverse := by
  have h := revStart_cons_revTail p₀ l
  rcases l.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
  · simp [revTail]
  · rw [List.concat_eq_append] at h ⊢
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
    have hrev : (p₀ :: (m ++ [b])).reverse = b :: (m.reverse ++ [p₀]) := by
      rw [List.reverse_cons, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons_append]
    rw [hrev] at h
    have htail : revTail p₀ (m ++ [b]) = m.reverse ++ [p₀] := (List.cons.inj h).2
    rw [htail, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]

theorem revStart_append {α : Type*} (p₀ : α) (l₁ l₂ : List α) :
    revStart p₀ (l₁ ++ l₂) = revStart (l₁.getLastD p₀) l₂ := by
  simp [revStart]

theorem revTail_append {α : Type*} (p₀ : α) (l₁ l₂ : List α) :
    revTail p₀ (l₁ ++ l₂) = revTail (l₁.getLastD p₀) l₂ ++ revTail p₀ l₁ := by
  have h1 := revStart_cons_revTail p₀ (l₁ ++ l₂)
  have h2 := revStart_cons_revTail (l₁.getLastD p₀) l₂
  have h3 := revStart_cons_revTail p₀ l₁
  have happ : (p₀ :: (l₁ ++ l₂)).reverse = (l₁.getLastD p₀ :: l₂).reverse ++ revTail p₀ l₁ := by
    cases l₁ with
    | nil => simp [revTail]
    | cons u t =>
      have hcons : (p₀ :: (u :: t ++ l₂)).reverse = l₂.reverse ++ (p₀ :: u :: t).reverse := by
        simp [List.reverse_append, List.append_assoc]
      rw [hcons, ← h3, List.reverse_cons, List.append_assoc]
      simp [revStart]
  rw [← h1, ← h2, List.cons_append] at happ
  exact (List.cons.inj happ).2

theorem revTail_length {α : Type*} (p₀ : α) (l : List α) :
    (revTail p₀ l).length = l.length := by
  have h := congrArg List.length (revStart_cons_revTail p₀ l)
  simp only [List.length_cons, List.length_reverse] at h
  omega

theorem revTail_ne_nil_iff {α : Type*} {p₀ : α} {l : List α} :
    revTail p₀ l ≠ [] ↔ l ≠ [] := by
  rw [← List.length_pos_iff, ← List.length_pos_iff, revTail_length]

theorem rev_nodup_iff {α : Type*} (p₀ : α) (l : List α) :
    (revStart p₀ l :: revTail p₀ l).Nodup ↔ (p₀ :: l).Nodup := by
  rw [revStart_cons_revTail, List.nodup_reverse]

/-- Reversing a walk negates nothing in a transposed weight matrix. -/
theorem walkWeight_transpose_rev {V : Type*} {α : Type*} [CommMonoid α]
    (W : Matrix V V α) (p₀ : V) (l : List V) :
    walkWeight W.transpose (revStart p₀ l) (revTail p₀ l) = walkWeight W p₀ l := by
  induction l generalizing p₀ with
  | nil => simp [revStart, revTail]
  | cons a t ih =>
    have hrev : revStart p₀ (a :: t) :: revTail p₀ (a :: t) =
        (revStart a t :: revTail a t) ++ [p₀] := by
      rw [revStart_cons_revTail, revStart_cons_revTail, List.reverse_cons]
    have hs : revStart p₀ (a :: t) = revStart a t := (List.cons.inj hrev).1
    have ht : revTail p₀ (a :: t) = revTail a t ++ [p₀] := (List.cons.inj hrev).2
    rw [hs, ht, walkWeight_append, ih a, revTail_getLastD, walkWeight_cons, walkWeight_nil,
      mul_one, Matrix.transpose_apply, walkWeight_cons, mul_comm]

/-! ### API lemmas for path shape predicates -/

@[simp] theorem isIncreasingPath_nil {n : ℕ} (p₀ : Fin n) : IsIncreasingPath p₀ [] :=
  List.isChain_singleton p₀

@[simp] theorem isDecreasingPath_nil {n : ℕ} (p₀ : Fin n) : IsDecreasingPath p₀ [] :=
  List.isChain_singleton p₀

@[simp] theorem isValleyPath_nil {n : ℕ} (p₀ : Fin n) : IsValleyPath p₀ [] := by
  simp [IsValleyPath]

@[simp] theorem isValleyPath_singleton {n : ℕ} (p₀ v : Fin n) : IsValleyPath p₀ [v] := by
  simp [IsValleyPath]

@[simp] theorem isProperPath_nil {n : ℕ} (p₀ : Fin n) : IsProperPath p₀ [] := by
  simp [IsProperPath]

@[simp] theorem isProperPath_singleton {n : ℕ} (p₀ v : Fin n) : IsProperPath p₀ [v] := by
  simp [IsProperPath]

@[simp] theorem isProperPath_pair {n : ℕ} (p₀ v w : Fin n) : IsProperPath p₀ [v, w] := by
  simp [IsProperPath]

/-- Every valley path is proper. -/
theorem IsValleyPath.isProperPath {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsValleyPath p₀ l) : IsProperPath p₀ l :=
  noAdjBoth_of_forall_not fun v hv => not_lt.mpr (h v hv)

theorem isIncreasingPath_iff_pairwise {n : ℕ} {p₀ : Fin n} {l : List (Fin n)} :
    IsIncreasingPath p₀ l ↔ (p₀ :: l).Pairwise (· < ·) :=
  List.isChain_iff_pairwise

theorem isDecreasingPath_iff_pairwise {n : ℕ} {p₀ : Fin n} {l : List (Fin n)} :
    IsDecreasingPath p₀ l ↔ (p₀ :: l).Pairwise (· > ·) :=
  List.isChain_iff_pairwise

theorem IsIncreasingPath.le_last {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsIncreasingPath p₀ l) : p₀ ≤ l.getLastD p₀ := by
  cases l with
  | nil => exact le_rfl
  | cons a t =>
    rw [List.getLastD_cons]
    have hp := (List.pairwise_cons.mp (isIncreasingPath_iff_pairwise.mp h)).1
    exact (hp _ (List.getLastD_mem_cons (l := t) (a := a))).le

theorem IsDecreasingPath.last_le {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsDecreasingPath p₀ l) : l.getLastD p₀ ≤ p₀ := by
  cases l with
  | nil => exact le_rfl
  | cons a t =>
    rw [List.getLastD_cons]
    have hp := (List.pairwise_cons.mp (isDecreasingPath_iff_pairwise.mp h)).1
    exact (hp _ (List.getLastD_mem_cons (l := t) (a := a))).le

theorem IsIncreasingPath.forall_le_last {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsIncreasingPath p₀ l) : ∀ v ∈ p₀ :: l, v ≤ l.getLastD p₀ := by
  have hp := isIncreasingPath_iff_pairwise.mp h
  intro v hv
  rcases l.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
  · simp only [List.mem_singleton] at hv
    simp [hv]
  · rw [List.concat_eq_append] at hp hv ⊢
    rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
    have hpb : (p₀ :: m) ++ [b] = p₀ :: (m ++ [b]) := rfl
    rw [← hpb, List.pairwise_append] at hp
    rw [← hpb, List.mem_append] at hv
    rcases hv with hvm | hvb
    · exact (hp.2.2 v hvm b List.mem_cons_self).le
    · simp only [List.mem_singleton] at hvb
      exact hvb.le

theorem IsDecreasingPath.forall_le_start {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsDecreasingPath p₀ l) : ∀ v ∈ p₀ :: l, v ≤ p₀ := by
  have hp := (List.pairwise_cons.mp (isDecreasingPath_iff_pairwise.mp h)).1
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hvl
  · exact le_rfl
  · exact (hp v hvl).le

theorem IsIncreasingPath.append_singleton {n : ℕ} {p₀ x : Fin n} {l : List (Fin n)}
    (h : IsIncreasingPath p₀ l) (hx : l.getLastD p₀ < x) :
    IsIncreasingPath p₀ (l ++ [x]) := by
  rw [isIncreasingPath_iff_pairwise] at h ⊢
  change ((p₀ :: l) ++ [x]).Pairwise (· < ·)
  rw [List.pairwise_append]
  refine ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact lt_of_le_of_lt ((isIncreasingPath_iff_pairwise.mpr h).forall_le_last a ha) hx

theorem IsDecreasingPath.cons {n : ℕ} {x p₀ : Fin n} {l : List (Fin n)}
    (h : IsDecreasingPath p₀ l) (hx : p₀ < x) :
    IsDecreasingPath x (p₀ :: l) :=
  List.isChain_cons_cons.mpr ⟨hx, h⟩

theorem IsIncreasingPath.split_append {n : ℕ} {p₀ : Fin n} {l₁ l₂ : List (Fin n)}
    (h : IsIncreasingPath p₀ (l₁ ++ l₂)) :
    IsIncreasingPath p₀ l₁ ∧ IsIncreasingPath (l₁.getLastD p₀) l₂ := by
  rw [isIncreasingPath_iff_pairwise] at h
  refine ⟨isIncreasingPath_iff_pairwise.mpr (h.sublist (by simp)), ?_⟩
  rw [isIncreasingPath_iff_pairwise]
  rcases l₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
  · simpa using h
  · rw [List.concat_eq_append] at h ⊢
    rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
    have hsub : List.Sublist (b :: l₂) (p₀ :: (m ++ [b] ++ l₂)) := by
      simp [List.append_assoc]
    exact h.sublist hsub

theorem IsDecreasingPath.split_append {n : ℕ} {p₀ : Fin n} {l₁ l₂ : List (Fin n)}
    (h : IsDecreasingPath p₀ (l₁ ++ l₂)) :
    IsDecreasingPath p₀ l₁ ∧ IsDecreasingPath (l₁.getLastD p₀) l₂ := by
  rw [isDecreasingPath_iff_pairwise] at h
  refine ⟨isDecreasingPath_iff_pairwise.mpr (h.sublist (by simp)), ?_⟩
  rw [isDecreasingPath_iff_pairwise]
  rcases l₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
  · simpa using h
  · rw [List.concat_eq_append] at h ⊢
    rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
    have hsub : List.Sublist (b :: l₂) (p₀ :: (m ++ [b] ++ l₂)) := by
      simp [List.append_assoc]
    exact h.sublist hsub

/-- Reversing swaps increasing and decreasing paths. -/
theorem isIncreasingPath_rev_iff {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) :
    IsIncreasingPath (revStart p₀ l) (revTail p₀ l) ↔ IsDecreasingPath p₀ l := by
  rw [isIncreasingPath_iff_pairwise, isDecreasingPath_iff_pairwise, revStart_cons_revTail,
    List.pairwise_reverse]

/-- Reversing swaps decreasing and increasing paths. -/
theorem isDecreasingPath_rev_iff {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) :
    IsDecreasingPath (revStart p₀ l) (revTail p₀ l) ↔ IsIncreasingPath p₀ l := by
  rw [isDecreasingPath_iff_pairwise, isIncreasingPath_iff_pairwise, revStart_cons_revTail,
    List.pairwise_reverse]

/-- Reversing preserves proper paths. -/
theorem isProperPath_rev_iff {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) :
    IsProperPath (revStart p₀ l) (revTail p₀ l) ↔ IsProperPath p₀ l := by
  unfold IsProperPath
  rw [revTail_getLastD, revTail_dropLast, noAdjBoth_reverse]
  simp only [revStart, min_comm]

/-- Reversing turns an `IsProperIncPath` into an `IsDecProperPath`. -/
theorem isDecProperPath_rev_of_properInc {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsProperIncPath p₀ l) :
    IsDecProperPath (revStart p₀ l) (revTail p₀ l) := by
  obtain ⟨l₁, l₂, rfl, hprop, hinc, hle⟩ := h
  refine ⟨revTail (l₁.getLastD p₀) l₂, revTail p₀ l₁, revTail_append p₀ l₁ l₂, ?_, ?_, ?_⟩
  · rw [revStart_append]
    exact (isDecreasingPath_rev_iff (l₁.getLastD p₀) l₂).mpr hinc
  · rw [revStart_append, revTail_getLastD]
    exact (isProperPath_rev_iff p₀ l₁).mpr hprop
  · rw [revTail_getLastD, revStart_append, revTail_getLastD]
    exact hle

/-- Reversing turns an `IsDecProperPath` into an `IsProperIncPath`. -/
theorem isProperIncPath_rev_of_decProper {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (h : IsDecProperPath p₀ l) :
    IsProperIncPath (revStart p₀ l) (revTail p₀ l) := by
  obtain ⟨l₁, l₂, rfl, hdec, hprop, hle⟩ := h
  refine ⟨revTail (l₁.getLastD p₀) l₂, revTail p₀ l₁, revTail_append p₀ l₁ l₂, ?_, ?_, ?_⟩
  · rw [revStart_append]
    exact (isProperPath_rev_iff (l₁.getLastD p₀) l₂).mpr hprop
  · rw [revStart_append, revTail_getLastD]
    exact (isIncreasingPath_rev_iff p₀ l₁).mpr hdec
  · rw [revStart_append, revTail_getLastD]
    simpa [revStart] using hle

/-- Reversing preserves `IsIjkPattern`. -/
theorem isIjkPattern_rev_iff {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) :
    IsIjkPattern (revStart p₀ l) (revTail p₀ l) ↔ IsIjkPattern p₀ l := by
  have fwd : ∀ (a : Fin n) (xs : List (Fin n)),
      IsIjkPattern a xs → IsIjkPattern (revStart a xs) (revTail a xs) := by
    rintro a xs (⟨hlt, hpi⟩ | ⟨hlt, hdp⟩)
    · right
      rw [revTail_getLastD]
      exact ⟨hlt, isDecProperPath_rev_of_properInc hpi⟩
    · left
      rw [revTail_getLastD]
      exact ⟨hlt, isProperIncPath_rev_of_decProper hdp⟩
  refine ⟨fun h => ?_, fwd p₀ l⟩
  have h2 := fwd (revStart p₀ l) (revTail p₀ l) h
  have hrs : revStart (revStart p₀ l) (revTail p₀ l) = p₀ := revTail_getLastD p₀ l
  have hrt : revTail (revStart p₀ l) (revTail p₀ l) = l := by
    have heq : p₀ :: revTail (revStart p₀ l) (revTail p₀ l) = p₀ :: l :=
      calc p₀ :: revTail (revStart p₀ l) (revTail p₀ l)
          = revStart (revStart p₀ l) (revTail p₀ l) :: revTail (revStart p₀ l) (revTail p₀ l) := by
            rw [hrs]
        _ = (revStart p₀ l :: revTail p₀ l).reverse := revStart_cons_revTail _ _
        _ = (p₀ :: l).reverse.reverse := by rw [revStart_cons_revTail]
        _ = p₀ :: l := List.reverse_reverse _
    exact (List.cons.inj heq).2
  rwa [hrs, hrt] at h2

/-! ### Cycle removal preserving path shapes -/

private theorem exists_split_of_not_nodup {V : Type*} :
    ∀ (i : V) (l : List V), ¬(i :: l).Nodup →
      ∃ (u : V) (p c s : List V), l = p ++ c ++ s ∧ p.getLastD i = u ∧ c ≠ [] ∧
        c.getLastD u = u
  | i, [], h => absurd (List.nodup_singleton i) h
  | i, v :: l, h => by
    rw [List.nodup_cons] at h
    by_cases hi : i ∈ v :: l
    · obtain ⟨s, t, hst⟩ := List.append_of_mem hi
      refine ⟨i, [], s ++ [i], t, by simp [hst], rfl, by simp, ?_⟩
      rw [List.getLastD_append]
      rfl
    · obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ :=
        exists_split_of_not_nodup v l (fun hn => h ⟨hi, hn⟩)
      exact ⟨u, v :: p, c, s, rfl, by rw [List.getLastD_cons, hp], hc, hcu⟩

private theorem getLastD_cycle_cut {V : Type*} {i u : V} {p c s : List V}
    (hp : p.getLastD i = u) (hcu : c.getLastD u = u) :
    (p ++ c ++ s).getLastD i = (p ++ s).getLastD i := by
  rw [List.getLastD_append, List.getLastD_append, List.getLastD_append, hp, hcu]

private theorem walkWeight_cycle_cut {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {V : Type*} {W : Matrix V V (MinTropical R)} {i u : V} {p c s : List V}
    (hp : p.getLastD i = u) (hcu : c.getLastD u = u) :
    walkWeight W i (p ++ c ++ s) = walkWeight W i (p ++ s) * walkWeight W u c := by
  rw [walkWeight_append, walkWeight_append, List.getLastD_append, hp, hcu, walkWeight_append, hp]
  exact mul_right_comm _ _ _

/-- Removing a closed subwalk `c` preserves `NoAdjBoth P` on the interior vertices `dropLast`. -/
theorem noAdjBoth_dropLast_cycle_cut {V : Type*} {P : V → Prop} {i u : V} {p c s : List V}
    (hp : p.getLastD i = u) (hc : c ≠ []) (hcu : c.getLastD u = u)
    (h : NoAdjBoth P (p ++ c ++ s).dropLast) :
    NoAdjBoth P (p ++ s).dropLast := by
  cases s with
  | nil =>
    simp only [List.append_nil] at h ⊢
    rw [List.dropLast_append_of_ne_nil hc] at h
    exact h.prefix.dropLast
  | cons a t =>
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    rw [List.dropLast_append_of_ne_nil hne] at h ⊢
    rw [List.append_assoc, noAdjBoth_append] at h
    rcases h with ⟨hp_no, hcs_no, _⟩
    rw [noAdjBoth_append] at hcs_no
    rcases hcs_no with ⟨_, hs_no, hcs_bdry⟩
    rw [noAdjBoth_append]
    refine ⟨hp_no, hs_no, fun x y hx hy => ?_⟩
    have hxu : x = u := by
      cases p with
      | nil => simp at hx
      | cons v p' =>
        rw [getLast?_cons_eq_some_getLastD] at hx
        rw [List.getLastD_cons] at hp
        exact (Option.some.inj hx).symm.trans hp
    have hcu' : c.getLast? = some u := by
      cases c with
      | nil => exact absurd rfl hc
      | cons v c' =>
        rw [getLast?_cons_eq_some_getLastD]
        rw [List.getLastD_cons] at hcu
        exact congrArg some hcu
    exact hcs_bdry u y hcu' hy |> fun hneg => hxu ▸ hneg

/-- Removing a closed subwalk preserves `IsProperPath`. -/
theorem isProperPath_cycle_cut {n : ℕ} {i u : Fin n} {p c s : List (Fin n)}
    (hp : p.getLastD i = u) (hc : c ≠ []) (hcu : c.getLastD u = u)
    (h : IsProperPath i (p ++ c ++ s)) :
    IsProperPath i (p ++ s) := by
  unfold IsProperPath at h ⊢
  rw [getLastD_cycle_cut hp hcu] at h
  exact noAdjBoth_dropLast_cycle_cut hp hc hcu h

/-- Removing a closed subwalk preserves `IsValleyPath`. -/
theorem isValleyPath_cycle_cut {n : ℕ} {i u : Fin n} {p c s : List (Fin n)}
    (hp : p.getLastD i = u) (hc : c ≠ []) (hcu : c.getLastD u = u)
    (h : IsValleyPath i (p ++ c ++ s)) :
    IsValleyPath i (p ++ s) := by
  intro v hv
  have hlast : (p ++ c ++ s).getLastD i = (p ++ s).getLastD i := getLastD_cycle_cut hp hcu
  rw [← hlast]
  apply h v
  cases s with
  | nil =>
    simp only [List.append_nil] at hv ⊢
    rw [List.dropLast_append_of_ne_nil hc]
    exact List.mem_append_left _ (List.dropLast_subset _ hv)
  | cons a t =>
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a t)] at hv ⊢
    rcases List.mem_append.mp hv with hvp | hvs
    · exact List.mem_append_left _ (List.mem_append_left _ hvp)
    · exact List.mem_append_right _ hvs

/-- Without negative cycles, any proper walk can be shortened to a simple proper path of at most
the same weight. -/
theorem exists_nodup_proper {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (i : Fin n) (l : List (Fin n)) (hprop : IsProperPath i l) :
    ∃ l' : List (Fin n), (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      IsProperPath i l' ∧ walkWeight W i l' ≤ walkWeight W i l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    by_cases hnd : (i :: l).Nodup
    · exact ⟨l, hnd, rfl, hprop, le_rfl⟩
    · obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup i l hnd
      have hcpos : 0 < c.length := List.length_pos_iff.mpr hc
      obtain ⟨l', hnd', hlast', hprop', hw'⟩ :=
        ih (p ++ s).length (by simp only [List.length_append] at hn ⊢; omega) (p ++ s)
          (isProperPath_cycle_cut hp hc hcu hprop) rfl
      refine ⟨l', hnd', by rw [hlast', getLastD_cycle_cut hp hcu], hprop', hw'.trans ?_⟩
      rw [walkWeight_cycle_cut hp hcu]
      exact le_mul_of_one_le_right' (hW u c hcu)

/-- Without negative cycles, any valley walk can be shortened to a simple valley path of at most
the same weight. -/
theorem exists_nodup_valley {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (i : Fin n) (l : List (Fin n)) (hval : IsValleyPath i l) :
    ∃ l' : List (Fin n), (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      IsValleyPath i l' ∧ walkWeight W i l' ≤ walkWeight W i l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    by_cases hnd : (i :: l).Nodup
    · exact ⟨l, hnd, rfl, hval, le_rfl⟩
    · obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup i l hnd
      have hcpos : 0 < c.length := List.length_pos_iff.mpr hc
      obtain ⟨l', hnd', hlast', hval', hw'⟩ :=
        ih (p ++ s).length (by simp only [List.length_append] at hn ⊢; omega) (p ++ s)
          (isValleyPath_cycle_cut hp hc hcu hval) rfl
      refine ⟨l', hnd', by rw [hlast', getLastD_cycle_cut hp hcu], hval', hw'.trans ?_⟩
      rw [walkWeight_cycle_cut hp hcu]
      exact le_mul_of_one_le_right' (hW u c hcu)

/-- Without negative cycles, any `IsProperIncPath` walk can be shortened to a simple
`IsProperIncPath` path of at most the same weight. -/
theorem exists_nodup_properInc {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (i : Fin n) (l : List (Fin n)) (hpat : IsProperIncPath i l) :
    ∃ l' : List (Fin n), (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      IsProperIncPath i l' ∧ walkWeight W i l' ≤ walkWeight W i l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    obtain ⟨l₁, l₂, rfl, hprop, hinc, hle⟩ := hpat
    by_cases hnd₁ : (i :: l₁).Nodup
    · by_cases hnd : (i :: (l₁ ++ l₂)).Nodup
      · exact ⟨l₁ ++ l₂, hnd, rfl, ⟨l₁, l₂, rfl, hprop, hinc, hle⟩, le_rfl⟩
      · have hnd₂ : (l₁.getLastD i :: l₂).Nodup :=
          (isIncreasingPath_iff_pairwise.mp hinc).imp (fun h => ne_of_lt h)
        have hmem_cross : ∃ v, v ∈ l₂ ∧ v ∈ (i :: l₁) := by
          by_contra hnone
          push Not at hnone
          apply hnd
          rw [← List.cons_append, List.nodup_append]
          refine ⟨hnd₁, (List.nodup_cons.mp hnd₂).2, fun a ha b hb hab => ?_⟩
          exact hnone b hb (hab ▸ ha)
        obtain ⟨v, hv₂, hv₁⟩ := hmem_cross
        obtain ⟨s₁, s₂, hs₂⟩ := List.append_of_mem hv₂
        have hv_gt : l₁.getLastD i < v :=
          (List.pairwise_cons.mp (isIncreasingPath_iff_pairwise.mp hinc)).1 v hv₂
        have hv_ne_i : v ≠ i := ne_of_gt (lt_of_le_of_lt hle hv_gt)
        have hv_in_l₁ : v ∈ l₁ := (List.mem_cons.mp hv₁).resolve_left hv_ne_i
        obtain ⟨p₁, p₂, hp₁⟩ := List.append_of_mem hv_in_l₁
        set p := p₁ ++ [v]
        set c := p₂ ++ s₁ ++ [v]
        have hp_last : p.getLastD i = v := by simp [p]
        have hc_ne : c ≠ [] := by simp [c]
        have hc_last : c.getLastD v = v := by simp [c]
        have heq : l₁ ++ l₂ = p ++ c ++ s₂ := by
          rw [hp₁, hs₂]
          simp [p, c, List.append_assoc]
        have hlen_lt : (p ++ s₂).length < m := by
          rw [← hn, heq]
          have : 0 < c.length := List.length_pos_iff.mpr hc_ne
          simp only [List.length_append]
          omega
        have hprop_p : IsProperPath i p := by
          unfold IsProperPath at hprop ⊢
          rw [hp_last, min_eq_left (le_of_lt (lt_of_le_of_lt hle hv_gt))]
          rw [min_eq_left hle] at hprop
          have hp_drop : p.dropLast = p₁ := by simp [p]
          rw [hp_drop]
          rw [hp₁] at hprop
          cases p₂ with
          | nil =>
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_singleton, List.append_nil] at hprop
            exact hprop
          | cons w p₂' =>
            have hne : v :: w :: p₂' ≠ [] := List.cons_ne_nil _ _
            rw [List.dropLast_append_of_ne_nil hne] at hprop
            exact hprop.prefix
        have hinc_s₂ : IsIncreasingPath v s₂ := by
          rw [hs₂] at hinc
          have hsub : List.Sublist (v :: s₂) (l₁.getLastD i :: (s₁ ++ v :: s₂)) :=
            List.sublist_cons_of_sublist _ (List.sublist_append_right s₁ (v :: s₂))
          exact isIncreasingPath_iff_pairwise.mpr
            ((isIncreasingPath_iff_pairwise.mp hinc).sublist hsub)
        have hpat' : IsProperIncPath i (p ++ s₂) :=
          ⟨p, s₂, rfl, hprop_p, hp_last ▸ hinc_s₂,
            hp_last ▸ le_of_lt (lt_of_le_of_lt hle hv_gt)⟩
        obtain ⟨l', hnd', hlast', hpat'', hw'⟩ := ih (p ++ s₂).length hlen_lt (p ++ s₂) hpat' rfl
        refine ⟨l', hnd', ?_, hpat'', hw'.trans ?_⟩
        · rw [hlast', heq, getLastD_cycle_cut hp_last hc_last]
        · rw [heq, walkWeight_cycle_cut hp_last hc_last]
          exact le_mul_of_one_le_right' (hW v c hc_last)
    · obtain ⟨u, p, c, s, hl₁_eq, hp, hc, hcu⟩ := exists_split_of_not_nodup i l₁ hnd₁
      have hcpos : 0 < c.length := List.length_pos_iff.mpr hc
      have hprop' : IsProperPath i (p ++ s) :=
        isProperPath_cycle_cut hp hc hcu (hl₁_eq ▸ hprop)
      have hlast_eq : (p ++ s).getLastD i = l₁.getLastD i := by
        rw [hl₁_eq, getLastD_cycle_cut hp hcu]
      have hpat' : IsProperIncPath i ((p ++ s) ++ l₂) :=
        ⟨p ++ s, l₂, rfl, hprop', hlast_eq.symm ▸ hinc, hlast_eq.symm ▸ hle⟩
      have hlen_lt : ((p ++ s) ++ l₂).length < m := by
        rw [← hn, hl₁_eq]
        simp only [List.length_append]
        omega
      obtain ⟨l', hnd', hlast', hpat'', hw'⟩ :=
        ih ((p ++ s) ++ l₂).length hlen_lt ((p ++ s) ++ l₂) hpat' rfl
      refine ⟨l', hnd', ?_, hpat'', hw'.trans ?_⟩
      · rw [hlast', List.getLastD_append, hlast_eq, List.getLastD_append]
      · rw [walkWeight_append W i (p ++ s) l₂, walkWeight_append W i l₁ l₂, hlast_eq]
        have h1 : walkWeight W i (p ++ s) ≤ walkWeight W i l₁ := by
          rw [hl₁_eq, walkWeight_cycle_cut hp hcu]
          exact le_mul_of_one_le_right' (hW u c hcu)
        exact mul_le_mul' h1 le_rfl

/-- Transposing a weight matrix preserves `NoNegCycle`. -/
theorem noNegCycle_transpose {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type*}
    {W : Matrix V V (MinTropical R)} (hW : NoNegCycle W) :
    NoNegCycle W.transpose := by
  intro i l hl
  have hrev := walkWeight_transpose_rev W.transpose i l
  rw [Matrix.transpose_transpose] at hrev
  rw [← hrev]
  have hs : revStart i l = i := hl
  have hlast : (revTail i l).getLastD i = i := by
    simpa [hs] using revTail_getLastD i l
  rw [hs]
  exact hW i (revTail i l) hlast

/-- Without negative cycles, any `IsDecProperPath` walk can be shortened to a simple
`IsDecProperPath` path of at most the same weight. -/
theorem exists_nodup_decProper {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (i : Fin n) (l : List (Fin n)) (hpat : IsDecProperPath i l) :
    ∃ l' : List (Fin n), (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      IsDecProperPath i l' ∧ walkWeight W i l' ≤ walkWeight W i l := by
  set s₀ := revStart i l
  have hrev_pat : IsProperIncPath s₀ (revTail i l) := isProperIncPath_rev_of_decProper hpat
  obtain ⟨r', hnd_r', hlast_r', hpat_r', hw_r'⟩ :=
    exists_nodup_properInc (noNegCycle_transpose hW) s₀ (revTail i l) hrev_pat
  have hstart_back : revStart s₀ r' = i := by
    rw [revStart, hlast_r']
    exact revTail_getLastD i l
  refine ⟨revTail s₀ r', ?_, ?_, ?_, ?_⟩
  · have hnd' := (rev_nodup_iff s₀ r').mpr hnd_r'
    rwa [hstart_back] at hnd'
  · have hlast' := revTail_getLastD s₀ r'
    rwa [hstart_back] at hlast'
  · have hdp := isDecProperPath_rev_of_properInc hpat_r'
    rwa [hstart_back] at hdp
  · have hw1 := walkWeight_transpose_rev W.transpose s₀ r'
    rw [Matrix.transpose_transpose, hstart_back] at hw1
    rw [hw1, ← walkWeight_transpose_rev W i l]
    exact hw_r'

/-! ### Relaxation sequences and path realization (Definition 2.1) -/

/-- A single in-place relaxation of entry `(i, j)` through pivot `k`:
`D[i, j] ← min(D[i, j], D[i, k] + D[k, j])`. -/
@[expose] def relaxEntry {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (MinTropical R)) (t : Fin n × Fin n × Fin n) :
    Matrix (Fin n) (Fin n) (MinTropical R) :=
  fun a b => if a = t.1 ∧ b = t.2.1 then D t.1 t.2.1 + D t.1 t.2.2 * D t.2.2 t.2.1 else D a b

/-- Execute a sequence of triple relaxations starting from `withOneDiag W`. -/
@[expose] def runSeq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) (T : List (Fin n × Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) (MinTropical R) :=
  T.foldl relaxEntry (withOneDiag W)

theorem runSeq_nil {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    runSeq W [] = withOneDiag W := rfl

theorem runSeq_append_singleton {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) (T : List (Fin n × Fin n × Fin n))
    (t : Fin n × Fin n × Fin n) :
    runSeq W (T ++ [t]) = relaxEntry (runSeq W T) t := by
  simp [runSeq]

/-- The `t n^2`-length prefix of the Floyd–Warshall KIJ sequence `T_{kij}(n)`
(Algorithm 1, Corollary 2.2, Lemma 3.3). -/
@[expose] def kijSeqPrefix (n t : ℕ) : List (Fin n × Fin n × Fin n) :=
  ((List.finRange n).take t).flatMap fun k =>
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j => (i, j, k)

/-- The full Floyd–Warshall KIJ sequence `T_{kij}(n)` of length `n^3` (Corollary 2.2). -/
@[expose] def kijSeq (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  kijSeqPrefix n n

/-- The full Incorrect Floyd–Warshall IJK sequence `T_{ijk}(n)` of length `n^3`
(Algorithm 2, Corollary 2.3). -/
@[expose] def ijkSeq (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).map fun k => (i, j, k)

/-- Output matrix of Algorithm 1 (KIJ Floyd–Warshall, `alg:kij`). -/
@[expose] def kijMatrix {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  runSeq W (kijSeq n)

/-- Output matrix of Algorithm 2 (IJK variant of Floyd–Warshall, `alg:ijk`). -/
@[expose] def ijkMatrix {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  runSeq W (ijkSeq n)

/-- Specification of the `Incorrect-APSP` computational problem (`main.tex:451-453`). -/
@[expose] def IsIncorrectApsp {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W M : Matrix (Fin n) (Fin n) (MinTropical R)) : Prop :=
  M = ijkMatrix W

/-- Subsequence of triples `(i, j, k)` whose three vertices are pairwise distinct. -/
@[expose] def distinctTriples {n : ℕ} (T : List (Fin n × Fin n × Fin n)) :
    List (Fin n × Fin n × Fin n) :=
  T.filter fun t => decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

theorem distinctTriples_nil {n : ℕ} :
    distinctTriples ([] : List (Fin n × Fin n × Fin n)) = [] := rfl

theorem distinctTriples_append_singleton {n : ℕ} (T : List (Fin n × Fin n × Fin n))
    (i j k : Fin n) :
    distinctTriples (T ++ [(i, j, k)]) =
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then distinctTriples T ++ [(i, j, k)] else distinctTriples T := by
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k <;> simp [distinctTriples, h]

/-- **Path realization** (Definition 2.1, `def:realize`): a path `p₀ :: l` is realized by a
sequence of 3-tuples `T` iff `l.length ≤ 1` or there exist an index `d < T.length` and a
nontrivial split `l = l₁ ++ l₂` such that `T[d] = (p₀, p_m, p_x)` and both subpaths are realized
by the strict prefix `T.take d`. -/
inductive Realized {n : ℕ} : List (Fin n × Fin n × Fin n) → Fin n → List (Fin n) → Prop
  | short (T : List (Fin n × Fin n × Fin n)) (p₀ : Fin n) (l : List (Fin n))
      (hl : l.length ≤ 1) : Realized T p₀ l
  | split {T : List (Fin n × Fin n × Fin n)} {p₀ : Fin n} {l₁ l₂ : List (Fin n)}
      (d : ℕ) (hd : d < T.length)
      (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
      (ht : T[d] = (p₀, (l₁ ++ l₂).getLastD p₀, l₁.getLastD p₀))
      (h₁ : Realized (T.take d) p₀ l₁)
      (h₂ : Realized (T.take d) (l₁.getLastD p₀) l₂) :
      Realized T p₀ (l₁ ++ l₂)

/-- Realization is monotone under extending the sequence on the right. -/
theorem Realized.mono_append {n : ℕ} {T₁ T₂ : List (Fin n × Fin n × Fin n)}
    {p₀ : Fin n} {l : List (Fin n)} (h : Realized T₁ p₀ l) :
    Realized (T₁ ++ T₂) p₀ l := by
  cases h with
  | short _ _ _ hl => exact .short _ _ _ hl
  | split d hd hl₁ hl₂ ht h₁ h₂ =>
    refine .split d (Nat.lt_of_lt_of_le hd (by simp)) hl₁ hl₂ ?_ ?_ ?_
    · rw [List.getElem_append_left hd, ht]
    · rwa [List.take_append_of_le_length hd.le]
    · rwa [List.take_append_of_le_length hd.le]

/-- Realization is monotone under taking a prefix. -/
theorem Realized.mono_prefix {n : ℕ} {T₁ T₂ : List (Fin n × Fin n × Fin n)}
    (hpref : T₁ <+: T₂) {p₀ : Fin n} {l : List (Fin n)} (h : Realized T₁ p₀ l) :
    Realized T₂ p₀ l := by
  obtain ⟨rest, rfl⟩ := hpref
  exact h.mono_append

/-- Characterizing realization after appending one triple `(i, j, k)`. -/
theorem realized_append_singleton_iff {n : ℕ} {T : List (Fin n × Fin n × Fin n)}
    {i j k p₀ : Fin n} {l : List (Fin n)} :
    Realized (T ++ [(i, j, k)]) p₀ l ↔
      Realized T p₀ l ∨
        (i = p₀ ∧ j = l.getLastD p₀ ∧
          ∃ l₁ l₂ : List (Fin n), l = l₁ ++ l₂ ∧ l₁ ≠ [] ∧ l₂ ≠ [] ∧
            l₁.getLastD p₀ = k ∧ Realized T p₀ l₁ ∧ Realized T k l₂) := by
  constructor
  · intro h
    cases h with
    | short _ _ _ hl => exact Or.inl (.short T p₀ l hl)
    | @split _ _ l₁ l₂ d hd hl₁ hl₂ ht h₁ h₂ =>
      simp only [List.length_append, List.length_singleton] at hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
      · left
        rw [List.getElem_append_left hlt] at ht
        rw [List.take_append_of_le_length hlt.le] at h₁ h₂
        exact .split d hlt hl₁ hl₂ ht h₁ h₂
      · right
        rw [List.getElem_append_right le_rfl] at ht
        simp only [Nat.sub_self, List.getElem_singleton, Prod.mk.injEq] at ht
        rw [List.take_left] at h₁ h₂
        obtain ⟨rfl, rfl, rfl⟩ := ht
        exact ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, h₁, h₂⟩
  · rintro (h | ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, h₁, h₂⟩)
    · exact h.mono_append
    · refine .split T.length (by simp) hl₁ hl₂ ?_ ?_ ?_
      · simp
      · simpa using h₁
      · simpa using h₂

/-- A triple appearing in `T` realizes any split whose two halves are realized before it. -/
theorem realized_of_split_mem {n : ℕ} {T₁ T₂ : List (Fin n × Fin n × Fin n)}
    {p₀ : Fin n} {l₁ l₂ : List (Fin n)}
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (h₁ : Realized T₁ p₀ l₁) (h₂ : Realized T₁ (l₁.getLastD p₀) l₂) :
    Realized (T₁ ++ (p₀, (l₁ ++ l₂).getLastD p₀, l₁.getLastD p₀) :: T₂) p₀ (l₁ ++ l₂) := by
  have hstep : Realized (T₁ ++ [(p₀, (l₁ ++ l₂).getLastD p₀, l₁.getLastD p₀)]) p₀ (l₁ ++ l₂) :=
    realized_append_singleton_iff.mpr (Or.inr ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, h₁, h₂⟩)
  simpa [List.append_assoc] using hstep.mono_append (T₂ := T₂)

/-- Simple paths have the same realization under `T` and `distinctTriples T`. -/
theorem realized_distinctTriples_iff {n : ℕ} (T : List (Fin n × Fin n × Fin n))
    {p₀ : Fin n} {l : List (Fin n)} (hnd : (p₀ :: l).Nodup) :
    Realized (distinctTriples T) p₀ l ↔ Realized T p₀ l := by
  induction T using List.reverseRecOn generalizing p₀ l with
  | nil =>
    rw [distinctTriples_nil]
  | append_singleton T t ih =>
    obtain ⟨i, j, k⟩ := t
    rw [distinctTriples_append_singleton]
    split_ifs with hdist
    · rw [realized_append_singleton_iff, realized_append_singleton_iff, ih hnd]
      constructor
      · rintro (h | ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, h₁, h₂⟩)
        · exact Or.inl h
        · have hnd₁ : (i :: l₁).Nodup := hnd.sublist (by simp)
          have hnd₂ : (l₁.getLastD i :: l₂).Nodup := by
            rcases l₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
            · exact absurd rfl hl₁
            · rw [List.concat_eq_append] at hnd ⊢
              rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
              exact hnd.sublist (by simp [List.append_assoc])
          exact Or.inr ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, (ih hnd₁).mp h₁, (ih hnd₂).mp h₂⟩
      · rintro (h | ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, h₁, h₂⟩)
        · exact Or.inl h
        · have hnd₁ : (i :: l₁).Nodup := hnd.sublist (by simp)
          have hnd₂ : (l₁.getLastD i :: l₂).Nodup := by
            rcases l₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
            · exact absurd rfl hl₁
            · rw [List.concat_eq_append] at hnd ⊢
              rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
              exact hnd.sublist (by simp [List.append_assoc])
          exact Or.inr ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, (ih hnd₁).mpr h₁, (ih hnd₂).mpr h₂⟩
    · rw [realized_append_singleton_iff, ih hnd]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨rfl, rfl, l₁, l₂, rfl, hl₁, hl₂, rfl, _, _⟩)
      · exact h
      · exfalso
        apply hdist
        rcases l₁.eq_nil_or_concat with rfl | ⟨m₁, b₁, rfl⟩
        · exact absurd rfl hl₁
        rcases l₂.eq_nil_or_concat with rfl | ⟨m₂, b₂, rfl⟩
        · exact absurd rfl hl₂
        rw [List.concat_eq_append, List.concat_eq_append] at hnd ⊢
        simp only [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
        have hnd' : (i :: (m₁ ++ b₁ :: (m₂ ++ [b₂]))).Nodup := by
          simpa [List.append_assoc] using hnd
        rw [List.nodup_cons] at hnd'
        have hne1 : i ≠ b₂ := fun he => hnd'.1 (by simp [he])
        have hne2 : i ≠ b₁ := fun he => hnd'.1 (by simp [he])
        have hsub : (b₁ :: (m₂ ++ [b₂])).Nodup :=
          hnd'.2.sublist (List.sublist_append_right m₁ _)
        have hne3 : b₂ ≠ b₁ := fun he => (List.nodup_cons.mp hsub).1 (by simp [he])
        exact ⟨hne1, hne2, hne3⟩

/-! ### Soundness and completeness of `runSeq` vs `Realized` -/

theorem relaxEntry_le {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (MinTropical R)) (t : Fin n × Fin n × Fin n) (a b : Fin n) :
    relaxEntry D t a b ≤ D a b := by
  unfold relaxEntry
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact add_le_left (D t.1 t.2.1) (D t.1 t.2.2 * D t.2.2 t.2.1)
  · exact le_rfl

/-- Entries of `runSeq` only decrease when appending more relaxations. -/
theorem runSeq_append_le {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R))
    (T₁ T₂ : List (Fin n × Fin n × Fin n)) (a b : Fin n) :
    runSeq W (T₁ ++ T₂) a b ≤ runSeq W T₁ a b := by
  induction T₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton T₂ t ih =>
    rw [← List.append_assoc, runSeq_append_singleton]
    exact (relaxEntry_le (runSeq W (T₁ ++ T₂)) t a b).trans ih

/-- **Walk soundness of `runSeq`**: every entry of `runSeq W T` is either `0` (`∞`) or the
weight of a walk realized by `T`. -/
theorem exists_realized_walk_of_runSeq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) (T : List (Fin n × Fin n × Fin n))
    (i j : Fin n) :
    runSeq W T i j = 0 ∨
      ∃ l : List (Fin n), l.getLastD i = j ∧ Realized T i l ∧
        walkWeight W i l = runSeq W T i j := by
  induction T using List.reverseRecOn generalizing i j with
  | nil =>
    rw [runSeq_nil]
    rcases eq_or_ne i j with rfl | hij
    · right
      exact ⟨[], rfl, .short [] i [] (by simp), by simp [withOneDiag]⟩
    · right
      exact ⟨[j], rfl, .short [] i [j] (by simp), by simp [withOneDiag, hij]⟩
  | append_singleton T t ih =>
    obtain ⟨u, v, k⟩ := t
    rw [runSeq_append_singleton]
    by_cases hij : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := hij
      simp only [relaxEntry, and_self, ↓reduceIte]
      rcases add_eq_or (runSeq W T i j) (runSeq W T i k * runSeq W T k j) with hadd | hadd
      · rw [hadd]
        rcases ih i j with h0 | ⟨l, hl, hr, hw⟩
        · exact Or.inl h0
        · exact Or.inr ⟨l, hl, hr.mono_append, hw⟩
      · rw [hadd]
        rcases ih i k with h1 | ⟨l₁, hl₁, hr₁, hw₁⟩
        · exact Or.inl (by rw [h1, zero_mul])
        rcases ih k j with h2 | ⟨l₂, hl₂, hr₂, hw₂⟩
        · exact Or.inl (by rw [h2, mul_zero])
        right
        cases l₁ with
        | nil =>
          simp only [List.getLastD_nil] at hl₁
          subst hl₁
          refine ⟨l₂, hl₂, hr₂.mono_append, ?_⟩
          rw [walkWeight_nil] at hw₁
          rw [← hw₁, one_mul, hw₂]
        | cons a₁ t₁ =>
          cases l₂ with
          | nil =>
            simp only [List.getLastD_nil] at hl₂
            subst hl₂
            refine ⟨a₁ :: t₁, hl₁, hr₁.mono_append, ?_⟩
            rw [walkWeight_nil] at hw₂
            rw [← hw₂, mul_one, hw₁]
          | cons a₂ t₂ =>
            refine ⟨(a₁ :: t₁) ++ (a₂ :: t₂), by rw [List.getLastD_append, hl₁, hl₂], ?_, ?_⟩
            · exact realized_append_singleton_iff.mpr
                (Or.inr ⟨rfl, by rw [List.getLastD_append, hl₁, hl₂], a₁ :: t₁, a₂ :: t₂, rfl,
                  List.cons_ne_nil _ _, List.cons_ne_nil _ _, hl₁, hr₁, hr₂⟩)
            · rw [walkWeight_append, hl₁, hw₁, hw₂]
    · simp only [relaxEntry, hij, ↓reduceIte]
      rcases ih i j with h0 | ⟨l, hl, hr, hw⟩
      · exact Or.inl h0
      · exact Or.inr ⟨l, hl, hr.mono_append, hw⟩

/-- **Walk completeness of `runSeq`**: under `NoNegCycle W`, `runSeq W T i j` is at most the
weight of every walk from `i` to `j` realized by `T`. -/
theorem runSeq_le_walkWeight_of_realized {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    {T : List (Fin n × Fin n × Fin n)} {i : Fin n} {l : List (Fin n)}
    (h : Realized T i l) :
    runSeq W T i (l.getLastD i) ≤ walkWeight W i l := by
  induction h with
  | short T p₀ l hl =>
    have h0 : runSeq W T p₀ (l.getLastD p₀) ≤ withOneDiag W p₀ (l.getLastD p₀) := by
      simpa [runSeq_nil] using runSeq_append_le W [] T p₀ (l.getLastD p₀)
    refine h0.trans ?_
    cases l with
    | nil => simp [withOneDiag]
    | cons v t =>
      cases t with
      | nil =>
        simp only [List.getLastD_cons, List.getLastD_nil, walkWeight_cons, walkWeight_nil, mul_one,
          withOneDiag]
        split_ifs with heq
        · subst heq
          simpa using hW p₀ [p₀] rfl
        · exact le_rfl
      | cons _ _ => simp at hl
  | @split T p₀ l₁ l₂ d hd hl₁ hl₂ ht _ _ ih₁ ih₂ =>
    have htake : T = T.take d ++ [T[d]] ++ T.drop (d + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hd,
        List.take_append_drop]
    have hstep : runSeq W (T.take d ++ [T[d]]) p₀ ((l₁ ++ l₂).getLastD p₀) ≤
        runSeq W (T.take d) p₀ (l₁.getLastD p₀) *
          runSeq W (T.take d) (l₁.getLastD p₀) (l₂.getLastD (l₁.getLastD p₀)) := by
      rw [runSeq_append_singleton, ht, relaxEntry]
      simp only [and_self, ↓reduceIte, List.getLastD_append]
      exact add_le_right _ _
    have hmono : runSeq W T p₀ ((l₁ ++ l₂).getLastD p₀) ≤
        runSeq W (T.take d ++ [T[d]]) p₀ ((l₁ ++ l₂).getLastD p₀) := by
      conv_lhs => rw [htake]
      exact runSeq_append_le W _ _ _ _
    calc runSeq W T p₀ ((l₁ ++ l₂).getLastD p₀)
        ≤ runSeq W (T.take d ++ [T[d]]) p₀ ((l₁ ++ l₂).getLastD p₀) := hmono
      _ ≤ runSeq W (T.take d) p₀ (l₁.getLastD p₀) *
            runSeq W (T.take d) (l₁.getLastD p₀) (l₂.getLastD (l₁.getLastD p₀)) := hstep
      _ ≤ walkWeight W p₀ l₁ * walkWeight W (l₁.getLastD p₀) l₂ := mul_le_mul' ih₁ ih₂
      _ = walkWeight W p₀ (l₁ ++ l₂) := (walkWeight_append W p₀ l₁ l₂).symm

/-- Under `NoNegCycle W`, the diagonal of `runSeq W T` stays identically `1` (tropical `0`). -/
theorem runSeq_diag_eq_one {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (T : List (Fin n × Fin n × Fin n)) (i : Fin n) :
    runSeq W T i i = 1 := by
  apply le_antisymm
  · simpa using runSeq_le_walkWeight_of_realized hW (.short T i [] (by simp))
  · rcases exists_realized_walk_of_runSeq W T i i with h0 | ⟨l, hl, _, hw⟩
    · exact h0 ▸ le_zero 1
    · exact hw ▸ hW i l hl

/-- Under `NoNegCycle W`, `runSeq W T` also has no negative cycles. -/
theorem noNegCycle_runSeq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (T : List (Fin n × Fin n × Fin n)) :
    NoNegCycle (runSeq W T) := by
  have expand : ∀ (i : Fin n) (l : List (Fin n)),
      walkWeight (runSeq W T) i l = 0 ∨
        ∃ l' : List (Fin n), l'.getLastD i = l.getLastD i ∧
          walkWeight W i l' = walkWeight (runSeq W T) i l := by
    intro i l
    induction l generalizing i with
    | nil => exact Or.inr ⟨[], rfl, rfl⟩
    | cons v t ih =>
      rw [walkWeight_cons, List.getLastD_cons]
      rcases exists_realized_walk_of_runSeq W T i v with h0 | ⟨l₁, hl₁, _, hw₁⟩
      · exact Or.inl (by rw [h0, zero_mul])
      rcases ih v with h0' | ⟨l₂, hl₂, hw₂⟩
      · exact Or.inl (by rw [h0', mul_zero])
      exact Or.inr ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂],
        by rw [walkWeight_append, hl₁, hw₁, hw₂]⟩
  intro i l hl
  rcases expand i l with h0 | ⟨l', hl', hw'⟩
  · exact h0 ▸ le_zero 1
  · exact hw' ▸ hW i l' (hl'.trans hl)

/-- Running `T₂` after `T₁` equals running `T₁ ++ T₂` under `NoNegCycle W`. -/
theorem runSeq_runSeq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (T₁ T₂ : List (Fin n × Fin n × Fin n)) :
    runSeq (runSeq W T₁) T₂ = runSeq W (T₁ ++ T₂) := by
  have hdiag : withOneDiag (runSeq W T₁) = runSeq W T₁ := by
    ext i j
    simp only [withOneDiag]
    split_ifs with hij
    · subst hij
      exact (runSeq_diag_eq_one hW T₁ i).symm
    · rfl
  rw [runSeq, hdiag, runSeq, runSeq, List.foldl_append]

/-- Under `NoNegCycle W`, non-distinct relaxation triples `(i, j, k)` are no-ops. -/
theorem runSeq_distinctTriples {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (T : List (Fin n × Fin n × Fin n)) :
    runSeq W (distinctTriples T) = runSeq W T := by
  induction T using List.reverseRecOn with
  | nil => rw [distinctTriples_nil]
  | append_singleton T t ih =>
    obtain ⟨i, j, k⟩ := t
    rw [distinctTriples_append_singleton]
    split_ifs with hdist
    · rw [runSeq_append_singleton, runSeq_append_singleton, ih]
    · rw [ih, runSeq_append_singleton]
      ext a b
      unfold relaxEntry
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        have hle : runSeq W T a b ≤ runSeq W T a k * runSeq W T k b := by
          by_cases hab' : a = b
          · subst hab'
            rw [runSeq_diag_eq_one hW T a]
            rcases exists_realized_walk_of_runSeq W T a k with h1 | ⟨l₁, hl₁, _, hw₁⟩
            · rw [h1, zero_mul]
              exact le_zero 1
            rcases exists_realized_walk_of_runSeq W T k a with h2 | ⟨l₂, hl₂, _, hw₂⟩
            · rw [h2, mul_zero]
              exact le_zero 1
            rw [← hw₁, ← hw₂, ← hl₁, ← walkWeight_append]
            exact hW a (l₁ ++ l₂) (by rw [List.getLastD_append, hl₁, hl₂])
          · by_cases hak : a = k
            · subst hak
              rw [runSeq_diag_eq_one hW T a, one_mul]
            · have hbk : b = k := by
                by_contra hne
                exact hdist ⟨hab', hak, hne⟩
              subst hbk
              rw [runSeq_diag_eq_one hW T b, mul_one]
        exact (add_eq_left hle).symm
      · rfl

/-! ### Lemma 3.3 (`lem:floydwarshall`) and Corollary 2.2 (`def:obvrel_kij`) -/

private theorem mem_kijSeqPrefix_iff {n t : ℕ} {x : Fin n × Fin n × Fin n} :
    x ∈ kijSeqPrefix n t ↔ (x.2.2 : ℕ) < t := by
  simp only [kijSeqPrefix, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk, i, j, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
    rw [List.getElem_take, List.getElem_finRange] at hget
    rw [List.length_take, List.length_finRange] at hidx
    have hval : (k : ℕ) = idx := congrArg Fin.val hget.symm
    change (k : ℕ) < t
    omega
  · intro hlt
    refine ⟨x.2.2, ?_, x.1, x.2.1, rfl⟩
    have hidx : (x.2.2 : ℕ) < ((List.finRange n).take t).length := by
      rw [List.length_take, List.length_finRange]
      exact lt_min hlt x.2.2.isLt
    have hget : ((List.finRange n).take t)[(x.2.2 : ℕ)]'hidx = x.2.2 := by
      rw [List.getElem_take, List.getElem_finRange]
      exact Fin.eta x.2.2 _
    exact hget ▸ List.getElem_mem hidx

/-- Length of `kijSeqPrefix n t` is `t * n ^ 2` for `t ≤ n`. -/
theorem length_kijSeqPrefix {n t : ℕ} (ht : t ≤ n) :
    (kijSeqPrefix n t).length = t * n ^ 2 := by
  simp only [kijSeqPrefix, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_take, Nat.min_eq_left ht]
  ring

/-- `kijSeqPrefix n (t + 1)` splits as `kijSeqPrefix n t` followed by the block for pivot `t`. -/
theorem kijSeqPrefix_succ {n t : ℕ} (ht : t < n) :
    kijSeqPrefix n (t + 1) =
      kijSeqPrefix n t ++
        ((List.finRange n).flatMap fun i =>
          (List.finRange n).map fun j => (i, j, ⟨t, ht⟩)) := by
  unfold kijSeqPrefix
  have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    have hget : (List.finRange n)[t]? = some ⟨t, ht⟩ := by
      rw [List.getElem?_eq_getElem (by simp [ht]), List.getElem_finRange]
      rfl
    rw [hget]
    simp
  rw [htake, List.flatMap_append, List.flatMap_singleton]

/-- **Lemma 3.3** (Key lemma of Floyd, `lem:floydwarshall`): for `0 ≤ t ≤ n`, a simple path
`p₀ :: l` is realized by the `t n²`-length prefix of `T_{kij}(n)` iff every interior vertex
has index `< t` (corresponding to `≤ t` in 1-based indexing). -/
theorem realized_kijSeqPrefix_iff {n t : ℕ} (ht : t ≤ n) {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) :
    Realized (kijSeqPrefix n t) p₀ l ↔ ∀ v ∈ l.dropLast, (v : ℕ) < t := by
  constructor
  · intro h
    have hgen : ∀ {T : List (Fin n × Fin n × Fin n)} {a : Fin n} {xs : List (Fin n)},
        Realized T a xs → (∀ x ∈ T, (x.2.2 : ℕ) < t) → ∀ v ∈ xs.dropLast, (v : ℕ) < t := by
      intro T a xs hr hT
      induction hr with
      | short _ _ xs hl =>
        intro v hv
        cases xs with
        | nil => simp at hv
        | cons _ rest =>
          cases rest with
          | nil => simp at hv
          | cons _ _ => simp at hl
      | @split T a l₁ l₂ d hd hl₁ hl₂ htd _ _ ih₁ ih₂ =>
        have hT' : ∀ x ∈ T.take d, (x.2.2 : ℕ) < t := fun x hx =>
          hT x (List.mem_of_mem_take hx)
        have hkd : ((l₁.getLastD a : Fin n) : ℕ) < t := by
          have hmem : T[d] ∈ T := List.getElem_mem hd
          have := hT T[d] hmem
          rwa [htd] at this
        intro v hv
        rw [List.dropLast_append_of_ne_nil hl₂] at hv
        rcases List.mem_append.mp hv with hv₁ | hv₂
        · rcases l₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
          · exact absurd rfl hl₁
          · rw [List.concat_eq_append, List.mem_append] at hv₁
            rcases hv₁ with hvm | hvb
            · exact ih₁ hT' v (by
                rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                  List.dropLast_singleton, List.append_nil]
                exact hvm)
            · simp only [List.mem_singleton] at hvb
              rw [hvb]
              simpa [List.concat_eq_append] using hkd
        · exact ih₂ hT' v hv₂
    exact hgen h fun x hx => mem_kijSeqPrefix_iff.mp hx
  · induction t generalizing p₀ l with
    | zero =>
      intro hall
      cases l with
      | nil => exact .short _ _ _ (by simp)
      | cons a rest =>
        cases rest with
        | nil => exact .short _ _ _ (by simp)
        | cons b rest' =>
          have := hall a (by simp)
          omega
    | succ t ih =>
      intro hall
      have ht' : t ≤ n := Nat.le_of_succ_le ht
      let pivot : Fin n := ⟨t, ht⟩
      by_cases hpiv : pivot ∈ l.dropLast
      · have hpiv_l : pivot ∈ l := List.dropLast_subset _ hpiv
        obtain ⟨s, u, rfl⟩ := List.append_of_mem hpiv_l
        have hu_ne : u ≠ [] := by
          rintro rfl
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hpiv
          have hnd_su : (s ++ [pivot]).Nodup := (List.nodup_cons.mp hnd).2
          rw [List.nodup_append] at hnd_su
          exact hnd_su.2.2 pivot hpiv pivot List.mem_cons_self rfl
        have hnd₁ : (p₀ :: (s ++ [pivot])).Nodup := hnd.sublist (by simp)
        have hnd₂ : (pivot :: u).Nodup := hnd.sublist (by
          exact List.sublist_cons_of_sublist _ (List.sublist_append_right s (pivot :: u)))
        have h₁ : Realized (kijSeqPrefix n t) p₀ (s ++ [pivot]) := by
          apply ih ht' hnd₁
          intro v hv
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hv
          have hv_mem : v ∈ (s ++ pivot :: u).dropLast := by
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
            exact List.mem_append_left _ hv
          have hv_lt : (v : ℕ) < t + 1 := hall v hv_mem
          have hv_ne : v ≠ pivot := by
            intro he
            subst he
            have hnd_l : (s ++ pivot :: u).Nodup := (List.nodup_cons.mp hnd).2
            rw [List.nodup_append] at hnd_l
            exact hnd_l.2.2 pivot hv pivot List.mem_cons_self rfl
          have : (v : ℕ) ≠ t := fun h => hv_ne (Fin.ext h)
          omega
        have h₂ : Realized (kijSeqPrefix n t) pivot u := by
          apply ih ht' hnd₂
          intro v hv
          have hv_mem : v ∈ (s ++ pivot :: u).dropLast := by
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_cons_of_ne_nil hu_ne]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
          have hv_lt : (v : ℕ) < t + 1 := hall v hv_mem
          have hv_ne : v ≠ pivot := fun he =>
            (List.nodup_cons.mp hnd₂).1 (he ▸ List.dropLast_subset _ hv)
          have : (v : ℕ) ≠ t := fun h => hv_ne (Fin.ext h)
          omega
        rw [kijSeqPrefix_succ ht]
        have hmem_blk : (p₀, ((s ++ [pivot]) ++ u).getLastD p₀, pivot) ∈
            ((List.finRange n).flatMap fun i =>
              (List.finRange n).map fun j => (i, j, pivot)) := by
          simp
        obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
        rw [hblk, ← List.append_assoc]
        have hsplit : s ++ pivot :: u = (s ++ [pivot]) ++ u := by simp
        rw [hsplit]
        have hlast₁ : (s ++ [pivot]).getLastD p₀ = pivot := by simp
        simpa only [hlast₁] using
          realized_of_split_mem (T₁ := kijSeqPrefix n t ++ b₁) (T₂ := b₂)
            (p₀ := p₀) (l₁ := s ++ [pivot]) (l₂ := u) (by simp) hu_ne
            h₁.mono_append (hlast₁.symm ▸ h₂.mono_append)
      · rw [kijSeqPrefix_succ ht]
        refine (ih ht' hnd ?_).mono_append
        intro v hv
        have hv_lt : (v : ℕ) < t + 1 := hall v hv
        have hv_ne : v ≠ pivot := fun he => hpiv (he ▸ hv)
        have : (v : ℕ) ≠ t := fun h => hv_ne (Fin.ext h)
        omega

/-- Every simple path on `Fin n` is realized by `kijSeq n`. -/
theorem realized_kijSeq_of_nodup {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) :
    Realized (kijSeq n) p₀ l :=
  (realized_kijSeqPrefix_iff le_rfl hnd).mpr fun v _ => v.isLt

/-- **Corollary 2.2** (`def:obvrel_kij`): under `NoNegCycle W`, `kijMatrix W i j` is the
greatest lower bound of weights of all simple paths from `i` to `j` realized by `T_{kij}(n)`. -/
theorem kijMatrix_isGLB_realized {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (i j : Fin n) :
    IsGLB {x | ∃ l : List (Fin n), (i :: l).Nodup ∧ l.getLastD i = j ∧
      Realized (kijSeq n) i l ∧ walkWeight W i l = x} (kijMatrix W i j) := by
  unfold kijMatrix
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨l, _, rfl, hr, rfl⟩
    exact runSeq_le_walkWeight_of_realized hW hr
  · rcases exists_realized_walk_of_runSeq W (kijSeq n) i j with h0 | ⟨l, hl, _, hw⟩
    · exact h0 ▸ le_zero b
    · obtain ⟨l', hnd', hlast', hle'⟩ := exists_nodup_walk hW i l
      have hge' : runSeq W (kijSeq n) i j ≤ walkWeight W i l' := by
        have := runSeq_le_walkWeight_of_realized hW (realized_kijSeq_of_nodup hnd')
        rwa [hlast', hl] at this
      have heq' : walkWeight W i l' = runSeq W (kijSeq n) i j := le_antisymm (hle'.trans_eq hw) hge'
      exact heq' ▸ hb ⟨l', hnd', hlast'.trans hl, realized_kijSeq_of_nodup hnd', rfl⟩

/-- Sequential KIJ execution (`kijMatrix W`) computes the exact shortest-distance matrix
`IsShortestDistances W (kijMatrix W)` (connecting `alg:kij` to `CslibFrontier`). -/
theorem isShortestDistances_kijMatrix {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    IsShortestDistances W (kijMatrix W) := by
  refine isShortestDistances_of_sound_complete hW (fun i j => ?_) (fun i l hnd => ?_)
  · exact (exists_realized_walk_of_runSeq W (kijSeq n) i j).imp id
      fun ⟨l, hl, _, hw⟩ => ⟨l, hl, hw⟩
  · exact runSeq_le_walkWeight_of_realized hW (realized_kijSeq_of_nodup hnd)

/-- Sequential KIJ execution agrees with `Cslib.Algorithms.ShortestPaths.fwStep` fold. -/
theorem kijMatrix_eq_foldl_fwStep {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    kijMatrix W = (List.finRange n).foldl fwStep (withOneDiag W) :=
  (isShortestDistances_kijMatrix hW).unique (isShortestDistances_foldl_fwStep hW List.mem_finRange)

/-! ### Public API characterization lemmas for downstream modules -/

theorem isIncreasingPath_cons {n : ℕ} {p₀ v : Fin n} {t : List (Fin n)} :
    IsIncreasingPath p₀ (v :: t) ↔ p₀ < v ∧ IsIncreasingPath v t :=
  List.isChain_cons_cons

theorem isDecreasingPath_cons {n : ℕ} {p₀ v : Fin n} {t : List (Fin n)} :
    IsDecreasingPath p₀ (v :: t) ↔ v < p₀ ∧ IsDecreasingPath v t :=
  List.isChain_cons_cons

theorem isValleyPath_iff {n : ℕ} {p₀ : Fin n} {l : List (Fin n)} :
    IsValleyPath p₀ l ↔ ∀ v ∈ l.dropLast, v ≤ min p₀ (l.getLastD p₀) :=
  Iff.rfl

theorem isProperPath_iff {n : ℕ} {p₀ : Fin n} {l : List (Fin n)} :
    IsProperPath p₀ l ↔ NoAdjBoth (fun v => min p₀ (l.getLastD p₀) < v) l.dropLast :=
  Iff.rfl

theorem revStart_eq_getLastD {n : ℕ} (p₀ : Fin n) (l : List (Fin n)) :
    revStart p₀ l = l.getLastD p₀ :=
  rfl

theorem revTail_nil {n : ℕ} (p₀ : Fin n) : revTail p₀ [] = [] :=
  rfl

theorem ijkSeq_eq_flatMap (n : ℕ) :
    ijkSeq n = (List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j =>
        (List.finRange n).map fun k => (i, j, k) :=
  rfl

theorem mem_ijkSeq {n : ℕ} (i j k : Fin n) : (i, j, k) ∈ ijkSeq n := by
  simp [ijkSeq]

theorem ijkMatrix_eq_runSeq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    ijkMatrix W = runSeq W (ijkSeq n) :=
  rfl

theorem ijkMatrix_withOneDiag {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    ijkMatrix (withOneDiag W) = ijkMatrix W := by
  unfold ijkMatrix runSeq
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [withOneDiag, hij]

theorem isIncorrectApsp_iff {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W M : Matrix (Fin n) (Fin n) (MinTropical R)} :
    IsIncorrectApsp W M ↔ M = ijkMatrix W :=
  Iff.rfl

theorem mem_distinctTriples_ne {n : ℕ} {T : List (Fin n × Fin n × Fin n)} {i j k : Fin n}
    (h : (i, j, k) ∈ distinctTriples T) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  simpa [distinctTriples] using (List.mem_filter.mp h).2

theorem mem_kijSeqPrefix_snd_lt {n t : ℕ} {x : Fin n × Fin n × Fin n}
    (hx : x ∈ kijSeqPrefix n t) : (x.2.2 : ℕ) < t := by
  simp only [kijSeqPrefix, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨k, hk, _, _, rfl⟩ := hx
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
  rw [List.getElem_take, List.getElem_finRange] at hget
  rw [List.length_take, List.length_finRange] at hidx
  have hval : (k : ℕ) = idx := congrArg Fin.val hget.symm
  change (k : ℕ) < t
  omega

end Papers.arxiv_2404_08173
