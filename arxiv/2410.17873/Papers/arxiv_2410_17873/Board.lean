module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Kunt, "Solving the n-Queens Problem in
   Higher Dimensions", arXiv:2410.17873 (v1), https://arxiv.org/abs/2410.17873. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.Chessboard.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# The Higher-Dimensional $(n, d)$-Queens Board and Attack Graph

This module formalizes Section 1 (Problem Definition) and the geometric line structure of
Section 2.1 (Base Model) of Tim Kunt, *Solving the n-Queens Problem in Higher Dimensions*
(`arXiv:2410.17873v1`).

## Main declarations

- `Papers.«arxiv-2410.17873».Queen`: a square $(a_1, \dots, a_d) \in \{1, \dots, n\}^d$ on the
  $(n, d)$-board (`main.tex:65`).
- `Papers.«arxiv-2410.17873».attacks`: the higher-dimensional queen attack relation
  (`main.tex:66-69`, Eq. (1)).
- `Papers.«arxiv-2410.17873».queenGraph`: the queen attack simple graph on `Queen n d`, bridged to
  `Combinatorics.Chessboard.queenGraph` at $d = 2$ via `queenGraphTwoIso`.
- `Papers.«arxiv-2410.17873».IsQueenSolution`, `IsPartialSolution`, `maxPartialSize`,
  `IsMaximalPartialSolution`: Problem 1, Problem 2, and $|Q_{\max}(n, d)|$ (`main.tex:71-91`).
- `Papers.«arxiv-2410.17873».AttackDirection`, `card_attackDirection`: canonical unordered attack
  directions and the exact count $(3^d - 1)/2$ (`main.tex:195`).
- `Papers.«arxiv-2410.17873».attackLine`, `attackLines`, `attacks_iff_exists_attackLine`: lines of
  attack and their equivalence with the attack relation (`main.tex:195-202`).
-/

public section

namespace Papers.arxiv_2410_17873

open Finset SimpleGraph

/-- A queen position on the $(n, d)$-board: an integer tuple $(a_1, \dots, a_d)$ satisfying
$1 \le a_i \le n$ for every coordinate $i \in \{1, \dots, d\}$ (`main.tex:65`). -/
@[ext]
structure Queen (n d : ℕ) where
  /-- The integer coordinate vector of the square. -/
  coord : Fin d → ℤ
  /-- Lower bound $1 \le a_i$ for every coordinate. -/
  lower : ∀ i, 1 ≤ coord i
  /-- Upper bound $a_i \le n$ for every coordinate. -/
  upper : ∀ i, coord i ≤ n

instance instDecidableEqQueen (n d : ℕ) : DecidableEq (Queen n d) :=
  fun q₁ q₂ ↦ decidable_of_iff (q₁.coord = q₂.coord)
    ⟨fun h ↦ Queen.ext h, fun h ↦ congrArg Queen.coord h⟩

/-- Explicit equivalence between the $(n, d)$-board `Queen n d` and `Fin d → Fin n` via
1-based indexing $a_i = k_i + 1$. -/
def queenEquivFin (n d : ℕ) : Queen n d ≃ (Fin d → Fin n) where
  toFun q i := ⟨(q.coord i - 1).toNat, by
    have h1 := q.lower i
    have h2 := q.upper i
    omega⟩
  invFun f := ⟨fun i ↦ (f i : ℤ) + 1, fun i ↦ by omega, fun i ↦ by
    have := (f i).isLt
    omega⟩
  left_inv q := by
    ext i
    have h1 := q.lower i
    simp only
    omega
  right_inv f := by
    ext i
    simp

instance instFintypeQueen (n d : ℕ) : Fintype (Queen n d) :=
  Fintype.ofEquiv (Fin d → Fin n) (queenEquivFin n d).symm

/-- The $(n, d)$-board has $n^d$ squares. -/
theorem card_queen (n d : ℕ) : Fintype.card (Queen n d) = n ^ d := by
  rw [Fintype.card_congr (queenEquivFin n d), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Two integer tuples $q_1, q_2 \in \mathbb{Z}^d$ attack each other if $q_1 \ne q_2$ and there
exist $m \in \mathbb{Z}$ and nonzero $\epsilon \in \{-1, 0, 1\}^d$ such that
$q_{1,i} = \epsilon_i m + q_{2,i}$ for all $i$ (`main.tex:66-69`, Eq. (1)). -/
def attacks {d : ℕ} (q₁ q₂ : Fin d → ℤ) : Prop :=
  q₁ ≠ q₂ ∧ ∃ (m : ℤ) (ε : Fin d → ℤ),
    (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧ (∃ i, ε i ≠ 0) ∧ ∀ i, q₁ i = ε i * m + q₂ i

lemma attacks_def {d : ℕ} (q₁ q₂ : Fin d → ℤ) :
    attacks q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ (m : ℤ) (ε : Fin d → ℤ),
      (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧ (∃ i, ε i ≠ 0) ∧ ∀ i, q₁ i = ε i * m + q₂ i := by
  rw [attacks]

theorem attacks_irrefl {d : ℕ} (q : Fin d → ℤ) : ¬ attacks q q :=
  fun h ↦ h.1 rfl

theorem attacks_symm {d : ℕ} {q₁ q₂ : Fin d → ℤ} (h : attacks q₁ q₂) : attacks q₂ q₁ := by
  rcases h with ⟨hne, m, ε, hε, hnz, hcoord⟩
  refine ⟨hne.symm, -m, ε, hε, hnz, fun i ↦ ?_⟩
  have hi := hcoord i
  linarith

/-- The queen attack simple graph on the $(n, d)$-board. -/
def queenGraph (n d : ℕ) : SimpleGraph (Queen n d) where
  Adj q₁ q₂ := attacks q₁.coord q₂.coord
  symm := ⟨fun _ _ h ↦ attacks_symm h⟩
  loopless := ⟨fun q h ↦ attacks_irrefl q.coord h⟩

@[simp]
lemma queenGraph_adj {n d : ℕ} {q₁ q₂ : Queen n d} :
    (queenGraph n d).Adj q₁ q₂ ↔ attacks q₁.coord q₂.coord := by
  rw [queenGraph]

/-- At dimension $d = 2$, `queenGraph n 2` is isomorphic to the canonical 2D chessboard queen graph
`Combinatorics.Chessboard.queenGraph (Combinatorics.Chessboard.squareBoard n)`. -/
def queenGraphTwoIso (n : ℕ) :
    queenGraph n 2 ≃g Combinatorics.Chessboard.queenGraph (Combinatorics.Chessboard.squareBoard n)
  where
  toFun q := ⟨(q.coord 0, q.coord 1), by
    rw [Combinatorics.Chessboard.mem_squareBoard_iff]
    exact ⟨q.lower 0, q.upper 0, q.lower 1, q.upper 1⟩⟩
  invFun z := ⟨fun i ↦ if i = 0 then z.1.1 else z.1.2,
    fun i ↦ by
      have hz := (Combinatorics.Chessboard.mem_squareBoard_iff).mp z.2
      fin_cases i
      · simpa using hz.1
      · simpa using hz.2.2.1,
    fun i ↦ by
      have hz := (Combinatorics.Chessboard.mem_squareBoard_iff).mp z.2
      fin_cases i
      · simpa using hz.2.1
      · simpa using hz.2.2.2⟩
  left_inv q := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    ext <;> rfl
  map_rel_iff' {q₁ q₂} := by
    change Combinatorics.Chessboard.queenAdj (q₁.coord 0, q₁.coord 1) (q₂.coord 0, q₂.coord 1) ↔
      attacks q₁.coord q₂.coord
    rw [Combinatorics.Chessboard.queenAdj_def, attacks_def]
    dsimp only
    constructor
    · rintro ⟨hne, hdir⟩
      have hne' : q₁.coord ≠ q₂.coord := fun h ↦ hne (by
        ext <;> [exact congrFun h 0; exact congrFun h 1])
      refine ⟨hne', ?_⟩
      rcases hdir with h0 | h1 | hdiag | hanti
      · refine ⟨q₁.coord 1 - q₂.coord 1, fun i ↦ if i = 0 then 0 else 1,
          fun i ↦ by fin_cases i <;> simp, ⟨1, by decide⟩, fun i ↦ ?_⟩
        fin_cases i <;> simp [h0]
      · refine ⟨q₁.coord 0 - q₂.coord 0, fun i ↦ if i = 0 then 1 else 0,
          fun i ↦ by fin_cases i <;> simp, ⟨0, by decide⟩, fun i ↦ ?_⟩
        fin_cases i <;> simp [h1]
      · refine ⟨q₁.coord 0 - q₂.coord 0, fun _ ↦ 1,
          fun _ ↦ Or.inr (Or.inr rfl), ⟨0, by decide⟩, fun i ↦ ?_⟩
        fin_cases i
        · simp
        · change q₁.coord 1 = 1 * (q₁.coord 0 - q₂.coord 0) + q₂.coord 1
          linarith
      · refine ⟨q₁.coord 0 - q₂.coord 0, fun i ↦ if i = 0 then 1 else -1,
          fun i ↦ by fin_cases i <;> simp, ⟨0, by decide⟩, fun i ↦ ?_⟩
        fin_cases i
        · simp
        · change q₁.coord 1 = (-1) * (q₁.coord 0 - q₂.coord 0) + q₂.coord 1
          linarith
    · rintro ⟨hne, m, ε, hε, _, hcoord⟩
      have hne' : (q₁.coord 0, q₁.coord 1) ≠ (q₂.coord 0, q₂.coord 1) := by
        intro h
        apply hne
        ext i
        fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      refine ⟨hne', ?_⟩
      have h0 := hcoord 0
      have h1 := hcoord 1
      rcases hε 0 with e0 | e0 | e0 <;> rcases hε 1 with e1 | e1 | e1 <;>
        simp only [e0, e1] at h0 h1
      · right; right; left; linarith
      · right; left; linarith
      · right; right; right; linarith
      · left; linarith
      · exfalso; apply hne'; ext <;> linarith
      · left; linarith
      · right; right; right; linarith
      · right; left; linarith
      · right; right; left; linarith

/-- A finite set of queens on the $(n, d)$-board is mutually non-attacking iff it is an
independent set in `queenGraph n d` (`main.tex:76, 85`). -/
def IsNonAttacking (n d : ℕ) (Q : Finset (Queen n d)) : Prop :=
  (queenGraph n d).IsIndepSet (Q : Set (Queen n d))

lemma isNonAttacking_iff {n d : ℕ} {Q : Finset (Queen n d)} :
    IsNonAttacking n d Q ↔
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ¬ attacks q₁.coord q₂.coord := by
  simp [IsNonAttacking, SimpleGraph.isIndepSet_iff, Set.Pairwise]

/-- Problem 1 (`main.tex:71-77`): a full solution to the $(n, d)$-queens problem is a mutually
non-attacking set of $n^{d-1}$ queens on the $(n, d)$-board. -/
def IsQueenSolution (n d : ℕ) (Q : Finset (Queen n d)) : Prop :=
  IsNonAttacking n d Q ∧ Q.card = n ^ (d - 1)

lemma isQueenSolution_iff {n d : ℕ} {Q : Finset (Queen n d)} :
    IsQueenSolution n d Q ↔ IsNonAttacking n d Q ∧ Q.card = n ^ (d - 1) := by
  rw [IsQueenSolution]

/-- Problem 2 (`main.tex:80-86`): a partial solution of size $k$ to the $(n, d)$-queens problem is
a mutually non-attacking set of $k$ queens on the $(n, d)$-board. -/
def IsPartialSolution (n d k : ℕ) (Q : Finset (Queen n d)) : Prop :=
  IsNonAttacking n d Q ∧ Q.card = k

lemma isPartialSolution_iff {n d k : ℕ} {Q : Finset (Queen n d)} :
    IsPartialSolution n d k Q ↔ IsNonAttacking n d Q ∧ Q.card = k := by
  rw [IsPartialSolution]

/-- The maximum cardinality $|Q_{\max}(n, d)|$ of a mutually non-attacking set of queens on the
$(n, d)$-board, equal to the independence number of `queenGraph n d` (`main.tex:89`). -/
noncomputable def maxPartialSize (n d : ℕ) : ℕ :=
  (queenGraph n d).indepNum

theorem maxPartialSize_def (n d : ℕ) : maxPartialSize n d = (queenGraph n d).indepNum := by
  rw [maxPartialSize]

/-- A maximal partial solution $Q_{\max}(n, d)$ achieves the maximum possible cardinality
`maxPartialSize n d` (`main.tex:89`). -/
def IsMaximalPartialSolution (n d : ℕ) (Q : Finset (Queen n d)) : Prop :=
  IsNonAttacking n d Q ∧ Q.card = maxPartialSize n d

lemma isMaximalPartialSolution_iff {n d : ℕ} {Q : Finset (Queen n d)} :
    IsMaximalPartialSolution n d Q ↔ IsNonAttacking n d Q ∧ Q.card = maxPartialSize n d := by
  rw [IsMaximalPartialSolution]

/-- Every mutually non-attacking set of queens has cardinality at most `maxPartialSize n d`. -/
theorem card_le_maxPartialSize {n d : ℕ} {Q : Finset (Queen n d)} (hQ : IsNonAttacking n d Q) :
    Q.card ≤ maxPartialSize n d :=
  hQ.card_le_indepNum

/-- There always exists a maximal partial solution achieving `maxPartialSize n d`. -/
theorem exists_isMaximalPartialSolution (n d : ℕ) :
    ∃ Q : Finset (Queen n d), IsMaximalPartialSolution n d Q := by
  obtain ⟨Q, hQ⟩ := (queenGraph n d).exists_isNIndepSet_indepNum
  exact ⟨Q, hQ.isIndepSet, hQ.card_eq⟩

/-! ### Attack Directions and Attack Lines (Section 2.1, `main.tex:195-202`) -/

/-- A canonical attack direction in dimension $d$: a ternary vector $\epsilon \in \{-1, 0, 1\}^d$
whose first nonzero entry is $+1$, representing an unordered pair $\{\epsilon, -\epsilon\}$. -/
@[ext]
structure AttackDirection (d : ℕ) where
  /-- The canonical direction vector in $\{-1, 0, 1\}^d$. -/
  dir : Fin d → ℤ
  /-- Every coordinate lies in $\{-1, 0, 1\}$. -/
  mem_ternary : ∀ i, dir i = -1 ∨ dir i = 0 ∨ dir i = 1
  /-- The first nonzero coordinate equals $+1$. -/
  first_pos : ∃ i₀ : Fin d, dir i₀ = 1 ∧ ∀ j : Fin d, j < i₀ → dir j = 0

instance instDecidableEqAttackDirection (d : ℕ) : DecidableEq (AttackDirection d) :=
  fun h₁ h₂ ↦ decidable_of_iff (h₁.dir = h₂.dir)
    ⟨fun h ↦ AttackDirection.ext h, fun h ↦ congrArg AttackDirection.dir h⟩

private def ternaryToInt (x : Fin 3) : ℤ := (x : ℤ) - 1

private lemma ternaryToInt_mem (x : Fin 3) :
    ternaryToInt x = -1 ∨ ternaryToInt x = 0 ∨ ternaryToInt x = 1 := by
  fin_cases x <;> simp [ternaryToInt]

private def intToTernary (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) : Fin 3 :=
  ⟨(z + 1).toNat, by rcases hz with rfl | rfl | rfl <;> decide⟩

private lemma ternaryToInt_intToTernary (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    ternaryToInt (intToTernary z hz) = z := by
  rcases hz with rfl | rfl | rfl <;> rfl

private lemma intToTernary_ternaryToInt (x : Fin 3) :
    intToTernary (ternaryToInt x) (ternaryToInt_mem x) = x := by
  fin_cases x <;> rfl

private abbrev NonzeroTernary (d : ℕ) :=
  {v : Fin d → Fin 3 // v ≠ fun _ ↦ 1}

private abbrev CanonicalTernary (d : ℕ) :=
  {v : Fin d → Fin 3 // ∃ i₀ : Fin d, v i₀ = 2 ∧ ∀ j : Fin d, j < i₀ → v j = 1}

private def attackDirectionEquivCanonical (d : ℕ) :
    AttackDirection d ≃ CanonicalTernary d where
  toFun h := ⟨fun i ↦ intToTernary (h.dir i) (h.mem_ternary i), by
    rcases h.first_pos with ⟨i₀, hi₀, hlt⟩
    refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
    · simp only [intToTernary, hi₀]; rfl
    · simp only [intToTernary, hlt j hj]; rfl⟩
  invFun v := ⟨fun i ↦ ternaryToInt (v.1 i), fun i ↦ ternaryToInt_mem (v.1 i), by
    rcases v.2 with ⟨i₀, hi₀, hlt⟩
    refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
    · simp [ternaryToInt, hi₀]
    · simp [ternaryToInt, hlt j hj]⟩
  left_inv h := by
    ext i
    exact ternaryToInt_intToTernary (h.dir i) (h.mem_ternary i)
  right_inv v := by
    ext i
    exact congrArg Fin.val (intToTernary_ternaryToInt (v.1 i))

instance instFintypeAttackDirection (d : ℕ) : Fintype (AttackDirection d) :=
  Fintype.ofEquiv
    {v : Fin d → Fin 3 // ∃ i₀ : Fin d, v i₀ = 2 ∧ ∀ j : Fin d, j < i₀ → v j = 1}
    { toFun := fun v ↦ ⟨fun i ↦ (v.1 i : ℤ) - 1,
        fun i ↦ by have := (v.1 i).isLt; omega,
        by
          rcases v.2 with ⟨i₀, hi₀, hlt⟩
          refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
          · rw [hi₀]; rfl
          · rw [hlt j hj]; rfl⟩
      invFun := fun h ↦ ⟨fun i ↦ ⟨(h.dir i + 1).toNat, by
          rcases h.mem_ternary i with h' | h' | h' <;> omega⟩,
        by
          rcases h.first_pos with ⟨i₀, hi₀, hlt⟩
          refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
          · ext; simp [hi₀]
          · ext; simp [hlt j hj]⟩
      left_inv := fun v ↦ by
        ext i
        dsimp only
        omega
      right_inv := fun h ↦ by
        ext i
        dsimp only
        rcases h.mem_ternary i with h' | h' | h' <;> omega }

private lemma exists_first_nonzero {d : ℕ} {ε : Fin d → ℤ} (h : ∃ i, ε i ≠ 0) :
    ∃ i₀ : Fin d, ε i₀ ≠ 0 ∧ ∀ j : Fin d, j < i₀ → ε j = 0 := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter (fun i ↦ ε i ≠ 0)
  have hs : s.Nonempty := by
    rcases h with ⟨i, hi⟩
    exact ⟨i, by simp [s, hi]⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun j hj ↦ ?_⟩
  by_contra hne
  exact absurd (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) (not_le.mpr hj)

private def negTernary (x : Fin 3) : Fin 3 :=
  match x with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private lemma negTernary_involutive : Function.Involutive negTernary := by
  intro x; fin_cases x <;> rfl

private lemma negTernary_eq_two_of_ne {x : Fin 3} (h1 : x ≠ 1) (h2 : x ≠ 2) :
    negTernary x = 2 := by
  fin_cases x <;> simp_all [negTernary]

private def firstNonOne {d : ℕ} (v : NonzeroTernary d) : Fin d :=
  (Finset.univ.filter (fun i ↦ v.1 i ≠ 1)).min' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply v.2
    funext i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun i ↦ v.1 i ≠ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem)

private lemma firstNonOne_ne {d : ℕ} (v : NonzeroTernary d) : v.1 (firstNonOne v) ≠ 1 := by
  have hmem := Finset.min'_mem (Finset.univ.filter (fun i ↦ v.1 i ≠ 1))
    (by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply v.2
      funext i
      by_contra hne
      have hmem' : i ∈ Finset.univ.filter (fun i ↦ v.1 i ≠ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at hmem'
      exact Finset.notMem_empty i hmem')
  exact (Finset.mem_filter.mp hmem).2

private lemma firstNonOne_min {d : ℕ} (v : NonzeroTernary d) {j : Fin d}
    (hj : j < firstNonOne v) : v.1 j = 1 := by
  by_contra hne
  have hle := Finset.min'_le (Finset.univ.filter (fun i ↦ v.1 i ≠ 1)) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  exact absurd hle (not_le.mpr hj)

private lemma firstNonOne_eq_of_first {d : ℕ} (v : NonzeroTernary d) {i₀ : Fin d}
    (hi₀ : v.1 i₀ ≠ 1) (hmin : ∀ j < i₀, v.1 j = 1) : firstNonOne v = i₀ := by
  rcases lt_trichotomy (firstNonOne v) i₀ with hlt | heq | hgt
  · exact absurd (hmin (firstNonOne v) hlt) (firstNonOne_ne v)
  · exact heq
  · exact absurd (firstNonOne_min v hgt) hi₀

private def nonzeroTernaryEquivSum (d : ℕ) :
    NonzeroTernary d ≃ CanonicalTernary d ⊕ CanonicalTernary d where
  toFun v :=
    if h2 : v.1 (firstNonOne v) = 2 then
      Sum.inl ⟨v.1, ⟨firstNonOne v, h2, fun j hj ↦ firstNonOne_min v hj⟩⟩
    else
      Sum.inr ⟨fun i ↦ negTernary (v.1 i), ⟨firstNonOne v,
        negTernary_eq_two_of_ne (firstNonOne_ne v) h2,
        fun j hj ↦ by dsimp only; rw [firstNonOne_min v hj]; rfl⟩⟩
  invFun s := match s with
    | Sum.inl c => ⟨c.1, by
        intro heq
        rcases c.2 with ⟨i₀, hi₀, _⟩
        have h0 := congrFun heq i₀
        rw [hi₀] at h0
        exact absurd h0 (by decide)⟩
    | Sum.inr c => ⟨fun i ↦ negTernary (c.1 i), by
        intro heq
        rcases c.2 with ⟨i₀, hi₀, _⟩
        have h0 := congrFun heq i₀
        simp only [hi₀] at h0
        exact absurd h0 (by decide)⟩
  left_inv v := by
    simp only
    split_ifs
    · rfl
    · ext i
      exact congrArg Fin.val (negTernary_involutive (v.1 i))
  right_inv s := by
    rcases s with ⟨v, i₀, hi₀, hmin⟩ | ⟨v, i₀, hi₀, hmin⟩
    · simp only
      split_ifs with h2
      · rfl
      · exfalso
        rw [firstNonOne_eq_of_first (i₀ := i₀) _ (by dsimp only; rw [hi₀]; decide) hmin] at h2
        exact h2 hi₀
    · simp only
      split_ifs with h2
      · exfalso
        rw [firstNonOne_eq_of_first (i₀ := i₀) _
          (by change negTernary (v i₀) ≠ 1; rw [hi₀]; decide)
          (fun j hj ↦ by change negTernary (v j) = 1; rw [hmin j hj]; rfl)] at h2
        change negTernary (v i₀) = 2 at h2
        rw [hi₀] at h2
        exact absurd h2 (by decide)
      · congr 1
        ext i
        exact congrArg Fin.val (negTernary_involutive (v i))

/-- Twice the number of canonical attack directions equals $3^d - 1$. -/
theorem two_mul_card_attackDirection (d : ℕ) :
    2 * Fintype.card (AttackDirection d) = 3 ^ d - 1 := by
  have h1 : Fintype.card (NonzeroTernary d) = 3 ^ d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_subtype_eq]
  have h2 := Fintype.card_congr (nonzeroTernaryEquivSum d)
  have h3 := Fintype.card_congr (attackDirectionEquivCanonical d)
  rw [h1, Fintype.card_sum] at h2
  omega

/-- There are exactly $(3^d - 1)/2$ attack directions of a queen on the $(n, d)$-board
(`main.tex:195`). -/
theorem card_attackDirection (d : ℕ) :
    Fintype.card (AttackDirection d) = (3 ^ d - 1) / 2 := by
  have h := two_mul_card_attackDirection d
  omega

/-- The line of squares on the $(n, d)$-board through $q_0$ in direction $h \in H_d$
(`main.tex:195-198`). -/
noncomputable def attackLine (n d : ℕ) (h : AttackDirection d) (q₀ : Queen n d) :
    Finset (Queen n d) := by
  classical
  exact Finset.univ.filter fun q ↦ ∃ m : ℤ, ∀ i, q.coord i = q₀.coord i + h.dir i * m

lemma mem_attackLine_iff {n d : ℕ} {h : AttackDirection d} {q₀ q : Queen n d} :
    q ∈ attackLine n d h q₀ ↔ ∃ m : ℤ, ∀ i, q.coord i = q₀.coord i + h.dir i * m := by
  classical
  simp [attackLine]

lemma self_mem_attackLine {n d : ℕ} (h : AttackDirection d) (q₀ : Queen n d) :
    q₀ ∈ attackLine n d h q₀ :=
  mem_attackLine_iff.mpr ⟨0, fun i ↦ by simp⟩

/-- The collection $L_h$ of all attack lines in direction $h \in H_d$ (`main.tex:198`). -/
noncomputable def attackLines (n d : ℕ) (h : AttackDirection d) : Set (Finset (Queen n d)) :=
  Set.range (attackLine n d h)

lemma mem_attackLines_iff {n d : ℕ} {h : AttackDirection d} {L : Finset (Queen n d)} :
    L ∈ attackLines n d h ↔ ∃ q₀ : Queen n d, L = attackLine n d h q₀ := by
  simp [attackLines, eq_comm]

/-- Every attack line is a clique in `queenGraph n d` (`main.tex:195`: "two or more queens in one
such line would attack each other"). -/
theorem isClique_attackLine {n d : ℕ} (h : AttackDirection d) (q₀ : Queen n d) :
    (queenGraph n d).IsClique (attackLine n d h q₀ : Set (Queen n d)) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rw [Finset.mem_coe, mem_attackLine_iff] at hq₁ hq₂
  rcases hq₁ with ⟨m₁, hm₁⟩
  rcases hq₂ with ⟨m₂, hm₂⟩
  rw [queenGraph_adj, attacks_def]
  refine ⟨fun hc ↦ hne (Queen.ext hc), m₁ - m₂, h.dir, h.mem_ternary, ?_, fun i ↦ ?_⟩
  · rcases h.first_pos with ⟨i₀, hi₀, _⟩
    exact ⟨i₀, by omega⟩
  · have := hm₁ i
    have := hm₂ i
    linarith

/-- Two distinct queens attack each other iff they share an attack line in some direction
$h \in H_d$ (`main.tex:195-202`). -/
theorem attacks_iff_exists_attackLine {n d : ℕ} {q₁ q₂ : Queen n d} (hne : q₁ ≠ q₂) :
    (queenGraph n d).Adj q₁ q₂ ↔
      ∃ h : AttackDirection d, ∃ L ∈ attackLines n d h, q₁ ∈ L ∧ q₂ ∈ L := by
  constructor
  · intro hadj
    rw [queenGraph_adj, attacks_def] at hadj
    rcases hadj with ⟨_, m, ε, hε, hnz, hcoord⟩
    obtain ⟨i₀, hi₀_ne, hi₀_min⟩ := exists_first_nonzero hnz
    rcases hε i₀ with he | he | he
    · let h : AttackDirection d :=
        ⟨fun i ↦ -ε i,
         fun i ↦ by rcases hε i with h' | h' | h' <;> simp [h'],
         ⟨i₀, by omega, fun j hj ↦ by simp [hi₀_min j hj]⟩⟩
      refine ⟨h, attackLine n d h q₂, ⟨q₂, rfl⟩, ?_, self_mem_attackLine h q₂⟩
      rw [mem_attackLine_iff]
      refine ⟨-m, fun i ↦ ?_⟩
      have := hcoord i
      simp only [h]
      linarith
    · exact absurd he hi₀_ne
    · let h : AttackDirection d := ⟨ε, hε, ⟨i₀, he, hi₀_min⟩⟩
      refine ⟨h, attackLine n d h q₂, ⟨q₂, rfl⟩, ?_, self_mem_attackLine h q₂⟩
      rw [mem_attackLine_iff]
      refine ⟨m, fun i ↦ ?_⟩
      have := hcoord i
      simp only [h]
      linarith
  · rintro ⟨h, L, hL, hq₁, hq₂⟩
    rw [mem_attackLines_iff] at hL
    rcases hL with ⟨q₀, rfl⟩
    exact isClique_attackLine h q₀ hq₁ hq₂ hne

/-- Every attack line on the $(n, d)$-board contains at most $n$ squares. -/
theorem card_attackLine_le {n d : ℕ} (h : AttackDirection d) (q₀ : Queen n d) :
    (attackLine n d h q₀).card ≤ n := by
  rcases h.first_pos with ⟨i₀, hi₀, _⟩
  let f : Queen n d → Fin n := fun q ↦ ⟨(q.coord i₀ - 1).toNat, by
    have := q.lower i₀
    have := q.upper i₀
    omega⟩
  have hinj : Set.InjOn f (attackLine n d h q₀ : Set (Queen n d)) := by
    intro q₁ hq₁ q₂ hq₂ hf
    rw [Finset.mem_coe, mem_attackLine_iff] at hq₁ hq₂
    rcases hq₁ with ⟨m₁, hm₁⟩
    rcases hq₂ with ⟨m₂, hm₂⟩
    have hval : (q₁.coord i₀ - 1).toNat = (q₂.coord i₀ - 1).toNat := congrArg Fin.val hf
    have h1 := q₁.lower i₀
    have h2 := q₂.lower i₀
    have hqeq : q₁.coord i₀ = q₂.coord i₀ := by omega
    have hm1 := hm₁ i₀
    have hm2 := hm₂ i₀
    rw [hi₀] at hm1 hm2
    have hmeq : m₁ = m₂ := by linarith
    ext i
    rw [hm₁ i, hm₂ i, hmeq]
  calc
    (attackLine n d h q₀).card
        = ((attackLine n d h q₀).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

end Papers.arxiv_2410_17873

end
