module

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.EquivalenceClasses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Cassaigne Map: Extension Trees and Factor Complexity `2n + 1`

Tree-extension invariance and exact factor complexity `p_L(n) = 2n + 1` for the Cassaigne TRIP
map `T(e, 23, 23)` whenever the coding sequence contains infinitely many `0`s and `1`s
(Garrity–Osterman, `arXiv:2410.02032`, Section 8, Theorem `Cassaigne`, `L2046`), proved under
standard Lean axioms.

## Main declarations

* `cassaigneSubst0`, `cassaigneSubst1`, `cassaigneSubst`, `cassaigneLangSeq`, `cassaigneLang`:
  substitutions and shifted coding languages for `(e, 23, 23)`.
* `HasInfinitelyManyOnes`, `permLanguage_revLanguage_cassaigneLangSeq`: exact self-twinning
  symmetry `permLanguage perm13 (revLanguage (cassaigneLangSeq seq n)) =`
  `cassaigneLangSeq (1 - seq) n`.
* `factorComplexity_cassaigneLangSeq_one`, `factorComplexity_cassaigneLangSeq_two`,
  `cassaigneLangSeq_isExtendable`: 21-state length-2 automaton showing `p(1) = 3`, `p(2) = 5`, and
  extendability.
* `multiplicity_cassaigneLangSeq_eq_zero`, `factorComplexity_cassaigneLangSeq`: tree preservation
  for extension graphs (`m(w) = 0`) and `p_L(n) = 2 * n + 1`.
-/

public section

namespace Papers.arxiv_2410_02032

/-! ### 1. Base Cassaigne Substitutions, Languages, and Self-Twinning Duality -/

section Basics
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

/-- First Cassaigne substitution `S₀(e, 23, 23) : 0 ↦ [1], 1 ↦ [0, 2], 2 ↦ [2]` (0-indexed). -/
def cassaigneSubst0 : Substitution (Fin 3) :=
    fun a ↦ match a with | 0 => [1] | 1 => [0, 2] | 2 => [2]
theorem cassaigneSubst0_def : cassaigneSubst0 = fun a : Fin 3 ↦ match a with
  | 0 => [1] | 1 => [0, 2] | 2 => [2] := by rfl
@[simp, grind =] theorem cassaigneSubst0_zero : cassaigneSubst0 0 = [1] := by rfl
@[simp, grind =] theorem cassaigneSubst0_one : cassaigneSubst0 1 = [0, 2] := by rfl
@[simp, grind =] theorem cassaigneSubst0_two : cassaigneSubst0 2 = [2] := by rfl

/-- Second Cassaigne substitution `S₁(e, 23, 23) : 0 ↦ [0], 1 ↦ [0, 2], 2 ↦ [1]` (0-indexed). -/
def cassaigneSubst1 : Substitution (Fin 3) :=
    fun a ↦ match a with | 0 => [0] | 1 => [0, 2] | 2 => [1]
theorem cassaigneSubst1_def : cassaigneSubst1 = fun a : Fin 3 ↦ match a with
  | 0 => [0] | 1 => [0, 2] | 2 => [1] := by rfl
@[simp, grind =] theorem cassaigneSubst1_zero : cassaigneSubst1 0 = [0] := by rfl
@[simp, grind =] theorem cassaigneSubst1_one : cassaigneSubst1 1 = [0, 2] := by rfl
@[simp, grind =] theorem cassaigneSubst1_two : cassaigneSubst1 2 = [1] := by rfl

/-- Indexed Cassaigne substitutions `S_b(e, 23, 23)` for `b : Fin 2`. -/
def cassaigneSubst (b : Fin 2) : Substitution (Fin 3) :=
  if b = 0 then cassaigneSubst0 else cassaigneSubst1
theorem cassaigneSubst_def (b : Fin 2) :
    cassaigneSubst b = if b = 0 then cassaigneSubst0 else cassaigneSubst1 := by rfl
@[simp, grind =] theorem cassaigneSubst_zero : cassaigneSubst 0 = cassaigneSubst0 := by rfl
@[simp, grind =] theorem cassaigneSubst_one : cassaigneSubst 1 = cassaigneSubst1 := by rfl

theorem cassaigneSubst0_eq_tripSubst0 : cassaigneSubst0 = tripSubst0 1 perm23 perm23 := by
  funext a; rw [tripSubst0_apply, compSubst_apply, compSubst_apply, permSubst_apply]
  fin_cases a <;> decide

theorem cassaigneSubst1_eq_tripSubst1 : cassaigneSubst1 = tripSubst1 1 perm23 perm23 := by
  funext a; rw [tripSubst1_apply, compSubst_apply, compSubst_apply, permSubst_apply]
  fin_cases a <;> decide

theorem cassaigneSubst_eq_tripSubst (b : Fin 2) :
    cassaigneSubst b = tripSubst 1 perm23 perm23 b := by
  rcases fin2_cases b with rfl | rfl
  · rw [cassaigneSubst_zero, tripSubst_zero, cassaigneSubst0_eq_tripSubst0]
  · rw [cassaigneSubst_one, tripSubst_one, cassaigneSubst1_eq_tripSubst1]

theorem cassaigneSubst_nonErasing (b : Fin 2) : NonErasing (cassaigneSubst b) := by
  intro a; rcases fin2_cases b with rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;> simp

/-- Shifted Cassaigne language `L^{(n)}` for coding sequence `seq : ℕ → Fin 2`. -/
def cassaigneLangSeq (seq : ℕ → Fin 2) (n : ℕ) : Language (Fin 3) :=
  codingLanguage (fun m ↦ cassaigneSubst (seq (n + m)))
theorem cassaigneLangSeq_def (seq : ℕ → Fin 2) (n : ℕ) :
    cassaigneLangSeq seq n = codingLanguage (fun m ↦ cassaigneSubst (seq (n + m))) := by rfl
@[simp, grind =] theorem mem_cassaigneLangSeq_iff (seq : ℕ → Fin 2) (n : ℕ) (w : Word3) :
    w ∈ cassaigneLangSeq seq n ↔
      ∃ m c, w <:+: codingSubst (fun r ↦ cassaigneSubst (seq (n + r))) m c := by rfl

/-- Base Cassaigne coding language `L^{(0)}` for `seq : ℕ → Fin 2`. -/
def cassaigneLang (seq : ℕ → Fin 2) : Language (Fin 3) := cassaigneLangSeq seq 0
theorem cassaigneLang_def (seq : ℕ → Fin 2) : cassaigneLang seq = cassaigneLangSeq seq 0 := by rfl
@[simp, grind =] theorem mem_cassaigneLang_iff (seq : ℕ → Fin 2) (w : Word3) :
    w ∈ cassaigneLang seq ↔ ∃ m c, w <:+: codingSubst (fun r ↦ cassaigneSubst (seq r)) m c := by
  simp [cassaigneLang_def]

theorem cassaigneLang_eq_codingLanguage (seq : ℕ → Fin 2) :
    cassaigneLang seq = codingLanguage (fun m ↦ tripSubst 1 perm23 perm23 (seq m)) := by
  rw [cassaigneLang_def, cassaigneLangSeq_def]; congr 1; funext m
  rw [Nat.zero_add, cassaigneSubst_eq_tripSubst]

/-- Predicate asserting that `seq : ℕ → Fin 2` takes value `1` infinitely often. -/
def HasInfinitelyManyOnes (seq : ℕ → Fin 2) : Prop := ∀ N : ℕ, ∃ n ≥ N, seq n = 1
theorem hasInfinitelyManyOnes_def (seq : ℕ → Fin 2) :
    HasInfinitelyManyOnes seq = ∀ N : ℕ, ∃ n ≥ N, seq n = 1 := by rfl
@[simp, grind =] theorem hasInfinitelyManyOnes_iff (seq : ℕ → Fin 2) :
    HasInfinitelyManyOnes seq ↔ ∀ N : ℕ, ∃ n ≥ N, seq n = 1 := by rfl
private lemma tripConj_perm13_twin_cassaigne :
    tripConjugate perm13 (tripTwin (1, perm23, perm23)) = (1, perm23, perm23) := by
  rw [tripConjugate_apply, tripTwin_apply]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · ext x; fin_cases x <;> decide

/-- Exact self-twinning symmetry: conjugating the reversal of `L^{(n)}(seq)` by `perm13`
produces `L^{(n)}(1 - seq)`. -/
theorem permLanguage_revLanguage_cassaigneLangSeq (seq : ℕ → Fin 2) (n : ℕ) :
    permLanguage perm13 (revLanguage (cassaigneLangSeq seq n)) =
      cassaigneLangSeq (fun m ↦ 1 - seq m) n := by
  have heq1 : cassaigneLangSeq seq n =
      codingLanguage (fun m ↦ tripSubst 1 perm23 perm23 (seq (n + m))) := by
    rw [cassaigneLangSeq_def]; congr 1; funext m; exact cassaigneSubst_eq_tripSubst _
  have heq2 : cassaigneLangSeq (fun m ↦ 1 - seq m) n =
      codingLanguage (fun m ↦ tripSubst 1 perm23 perm23 (1 - seq (n + m))) := by
    rw [cassaigneLangSeq_def]; congr 1; funext m; exact cassaigneSubst_eq_tripSubst _
  rw [heq1, heq2, revLanguage_codingLanguage_trip, permLanguage_codingLanguage_trip]
  have hp1 : perm13 * (1 * perm13) = 1 := by ext x; fin_cases x <;> decide
  have hp2 : perm12 * perm23 * perm13⁻¹ = perm23 := by ext x; fin_cases x <;> decide
  rw [hp1, hp2]
private lemma substWord_id {A : Type*} (w : List A) : substWord List.singleton w = w := by
  induction w with | nil => rfl | cons a _ ih => rw [substWord_cons, List.singleton, ih]; rfl
private lemma codingSubst_one {A : Type*} (σ : ℕ → Substitution A) : codingSubst σ 1 = σ 0 := by
  funext x; rw [codingSubst_succ, codingSubst_zero, compSubst_apply, substWord_id]
private lemma codingSubst_shift {A : Type*} (σ : ℕ → Substitution A) (a b : ℕ) :
    codingSubst σ (a + b) = compSubst (codingSubst σ a) (codingSubst (fun r ↦ σ (a + r)) b) := by
  induction b with
  | zero => funext x; rw [Nat.add_zero, compSubst_apply, codingSubst_zero]
            exact (substWord_singleton (codingSubst σ a) x).symm
  | succ b ih => rw [← add_assoc, codingSubst_succ, ih, codingSubst_succ]
                 funext x; simp only [compSubst_apply, substWord_compSubst]

theorem nil_mem_cassaigneLangSeq (seq : ℕ → Fin 2) (n : ℕ) : [] ∈ cassaigneLangSeq seq n :=
  ⟨0, 0, List.nil_infix⟩

theorem letter_mem_cassaigneLangSeq (seq : ℕ → Fin 2) (n : ℕ) (c : Fin 3) :
    [c] ∈ cassaigneLangSeq seq n := by
  rcases fin3_cases c with rfl | rfl | rfl
  · refine ⟨1, 1, [], [2], ?_⟩; rw [codingSubst_one, Nat.add_zero]
    rcases fin2_cases (seq n) with h | h <;> simp [h]
  · rcases fin2_cases (seq n) with h | h <;>
      [exact ⟨1, 0, by rw [codingSubst_one, Nat.add_zero, h]; simp⟩;
       exact ⟨1, 2, by rw [codingSubst_one, Nat.add_zero, h]; simp⟩]
  · refine ⟨1, 1, [0], [], ?_⟩; rw [codingSubst_one, Nat.add_zero]
    rcases fin2_cases (seq n) with h | h <;> simp [h]

theorem substWord_cassaigneSubst_mem {seq : ℕ → Fin 2} {n : ℕ} {v : Word3}
    (hv : v ∈ cassaigneLangSeq seq (n + 1)) :
    substWord (cassaigneSubst (seq n)) v ∈ cassaigneLangSeq seq n := by
  rcases hv with ⟨m, c, p, q, hpq⟩; refine ⟨1 + m, c, ?_⟩
  rw [codingSubst_shift, compSubst_apply, codingSubst_one, Nat.add_zero,
    show (fun r ↦ cassaigneSubst (seq (n + (1 + r)))) = fun r ↦ cassaigneSubst (seq (n + 1 + r))
      from funext fun r ↦ by simp only [Nat.add_assoc]]
  exact ⟨substWord (cassaigneSubst (seq n)) p, substWord (cassaigneSubst (seq n)) q,
    by rw [← substWord_append, ← substWord_append, hpq]⟩

theorem mem_cassaigneLangSeq_iff_factor_subst {seq : ℕ → Fin 2} {n : ℕ} {w : Word3} :
    w ∈ cassaigneLangSeq seq n ↔
      ∃ v ∈ cassaigneLangSeq seq (n + 1), w <:+: substWord (cassaigneSubst (seq n)) v := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hw⟩ ↦ (cassaigneLangSeq seq n).isFactor_mem hw
    (substWord_cassaigneSubst_mem hv)⟩
  rcases hw with ⟨m, c, hwc⟩; cases m with
  | zero =>
    simp only [codingSubst_zero] at hwc; rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩
    · exact ⟨[], nil_mem_cassaigneLangSeq seq (n + 1), List.nil_infix⟩
    · obtain rfl : a = c := List.mem_singleton.1 (hwc.subset List.mem_cons_self)
      rcases fin2_cases (seq n) with h | h <;> rcases fin3_cases a with rfl | rfl | rfl
      · exact ⟨[1], letter_mem_cassaigneLangSeq seq (n + 1) 1, ⟨[], [2], by simp [h]⟩⟩
      · exact ⟨[0], letter_mem_cassaigneLangSeq seq (n + 1) 0, by simp [h]⟩
      · exact ⟨[2], letter_mem_cassaigneLangSeq seq (n + 1) 2, by simp [h]⟩
      · exact ⟨[0], letter_mem_cassaigneLangSeq seq (n + 1) 0, by simp [h]⟩
      · exact ⟨[2], letter_mem_cassaigneLangSeq seq (n + 1) 2, by simp [h]⟩
      · exact ⟨[1], letter_mem_cassaigneLangSeq seq (n + 1) 1, ⟨[0], [], by simp [h]⟩⟩
    · have hlen := hwc.length_le; simp [List.singleton] at hlen
  | succ m =>
    rw [show m + 1 = 1 + m by omega, codingSubst_shift, compSubst_apply, codingSubst_one,
      Nat.add_zero, show (fun r ↦ cassaigneSubst (seq (n + (1 + r)))) =
        fun r ↦ cassaigneSubst (seq (n + 1 + r)) from funext fun r ↦ by simp only [Nat.add_assoc]]
      at hwc
    exact ⟨_, ⟨m, c, List.infix_rfl⟩, hwc⟩

end Basics

/-! ### 2. 9-Bit Bipartite Graphs on `Fin 3 × Fin 3` -/

section BGraph

private structure BGraph where
  e00 : Bool
  e01 : Bool
  e02 : Bool
  e10 : Bool
  e11 : Bool
  e12 : Bool
  e20 : Bool
  e21 : Bool
  e22 : Bool
  deriving DecidableEq
private def hasGEdge (G : BGraph) (a b : Fin 3) : Bool := match a, b with
  | 0, 0 => G.e00 | 0, 1 => G.e01 | 0, 2 => G.e02
  | 1, 0 => G.e10 | 1, 1 => G.e11 | 1, 2 => G.e12
  | 2, 0 => G.e20 | 2, 1 => G.e21 | 2, 2 => G.e22
private def ofPredG (p : Fin 3 → Fin 3 → Bool) : BGraph :=
  ⟨p 0 0, p 0 1, p 0 2, p 1 0, p 1 1, p 1 2, p 2 0, p 2 1, p 2 2⟩
private lemma hasGEdge_ofPredG (p : Fin 3 → Fin 3 → Bool) (a b : Fin 3) :
    hasGEdge (ofPredG p) a b = p a b := by fin_cases a <;> fin_cases b <;> rfl
private lemma extG {G₁ G₂ : BGraph} (h : ∀ a b : Fin 3, hasGEdge G₁ a b = hasGEdge G₂ a b) :
    G₁ = G₂ := by
  rcases G₁; rcases G₂
  exact congrArg (fun p : Fin 3 → Fin 3 → Bool ↦ ofPredG p) (funext fun a ↦ funext fun b ↦ h a b)
    |> fun h' ↦ by simpa [ofPredG, hasGEdge] using h'
private lemma forall_bgraph_iff (P : BGraph → Prop) : (∀ G : BGraph, P G) ↔
    ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
      P ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩ :=
  ⟨fun h _ _ _ _ _ _ _ _ _ ↦ h _, fun h ⟨_, _, _, _, _, _, _, _, _⟩ ↦ h _ _ _ _ _ _ _ _ _⟩
private def bCount3 (x y z : Bool) : Nat := x.toNat + y.toNat + z.toNat
private def gEdgeCard (G : BGraph) : Nat :=
  bCount3 G.e00 G.e01 G.e02 + bCount3 G.e10 G.e11 G.e12 + bCount3 G.e20 G.e21 G.e22
private def hasLeft (G : BGraph) (a : Fin 3) : Bool :=
    hasGEdge G a 0 || hasGEdge G a 1 || hasGEdge G a 2
private def hasRight (G : BGraph) (b : Fin 3) : Bool :=
    hasGEdge G 0 b || hasGEdge G 1 b || hasGEdge G 2 b
private def gLeftCard (G : BGraph) : Nat := bCount3 (hasLeft G 0) (hasLeft G 1) (hasLeft G 2)
private def gRightCard (G : BGraph) : Nat := bCount3 (hasRight G 0) (hasRight G 1) (hasRight G 2)
private def gMult (G : BGraph) : Int := (gEdgeCard G : Int) - gLeftCard G - gRightCard G + 1
private def gLe (G₁ G₂ : BGraph) : Bool :=
  (!G₁.e00 || G₂.e00) && (!G₁.e01 || G₂.e01) && (!G₁.e02 || G₂.e02) &&
  (!G₁.e10 || G₂.e10) && (!G₁.e11 || G₂.e11) && (!G₁.e12 || G₂.e12) &&
  (!G₁.e20 || G₂.e20) && (!G₁.e21 || G₂.e21) && (!G₁.e22 || G₂.e22)
private def reachStepR (G : BGraph) (l : Bool × Bool × Bool) : Bool × Bool × Bool :=
  ((l.1 && G.e00) || (l.2.1 && G.e10) || (l.2.2 && G.e20),
   (l.1 && G.e01) || (l.2.1 && G.e11) || (l.2.2 && G.e21),
   (l.1 && G.e02) || (l.2.1 && G.e12) || (l.2.2 && G.e22))
private def reachStepL (G : BGraph) (r : Bool × Bool × Bool) : Bool × Bool × Bool :=
  ((r.1 && G.e00) || (r.2.1 && G.e01) || (r.2.2 && G.e02),
   (r.1 && G.e10) || (r.2.1 && G.e11) || (r.2.2 && G.e12),
   (r.1 && G.e20) || (r.2.1 && G.e21) || (r.2.2 && G.e22))
private def isConnectedG (G : BGraph) : Bool :=
  let l0 := if hasLeft G 0 then (true, false, false)
    else if hasLeft G 1 then (false, true, false) else (false, false, hasLeft G 2)
  let r1 := reachStepR G l0
  let l1 := (l0.1 || (reachStepL G r1).1, l0.2.1 || (reachStepL G r1).2.1,
    l0.2.2 || (reachStepL G r1).2.2)
  let r2 := reachStepR G l1
  let l2 := (l1.1 || (reachStepL G r2).1, l1.2.1 || (reachStepL G r2).2.1,
    l1.2.2 || (reachStepL G r2).2.2)
  let r3 := reachStepR G l2
  (!hasLeft G 0 || l2.1) && (!hasLeft G 1 || l2.2.1) && (!hasLeft G 2 || l2.2.2) &&
  (!hasRight G 0 || r3.1) && (!hasRight G 1 || r3.2.1) && (!hasRight G 2 || r3.2.2)
private def isCassaigneTree (G : BGraph) : Bool :=
  (0 < gEdgeCard G) && (gMult G == 0) && isConnectedG G &&
  (!(hasLeft G 1 && hasLeft G 2) || ((G.e10 && G.e20) || (G.e11 && G.e21) || (G.e12 && G.e22))) &&
  (!(hasRight G 0 && hasRight G 1) || ((G.e00 && G.e01) || (G.e10 && G.e11) || (G.e20 && G.e21)))
private def dualGraph13 (G : BGraph) : BGraph := ofPredG fun a b ↦ hasGEdge G (perm13 b) (perm13 a)
private def perm01F3 (d : Fin 3) : Fin 3 := match d with | 0 => 1 | 1 => 0 | 2 => 2
private def case1Step (E1 : BGraph) : BGraph := ofPredG fun a b ↦ match a with
  | 0 => false
  | 1 => hasGEdge E1 0 (perm01F3 b)
  | 2 => hasGEdge E1 1 (perm01F3 b) || hasGEdge E1 2 (perm01F3 b)
private def case2Step (E1 : BGraph) (s10 s11 s12 : Bool) : BGraph :=
  let s1 : Fin 3 → Bool := fun d ↦ match d with | 0 => s10 | 1 => s11 | 2 => s12
  ofPredG fun a b ↦ if a = 0 then s1 (perm01F3 b) else hasGEdge (case1Step E1) a b
private def isValidPair12 (s10 s11 s12 r0 r1 r2 : Bool) : Bool :=
  !(s10 || s11 || s12) || (bCount3 (s10 && r0) (s11 && r1) (s12 && r2) == 1 &&
    (!((s10 || r0) && (s11 || r1)) || (s10 && s11) || (r0 && r1)))
private lemma isCassaigneTree_dualGraph13 (G : BGraph) :
    isCassaigneTree G = true → isCassaigneTree (dualGraph13 G) = true := by
  revert G; rw [forall_bgraph_iff]; decide
private lemma isCassaigneTree_case1Step (E1 : BGraph) :
    isCassaigneTree E1 = true → isCassaigneTree (case1Step E1) = true := by
  revert E1; rw [forall_bgraph_iff]; decide
private lemma isValidPair12_of_isCassaigneTree (Eu : BGraph) :
    isCassaigneTree Eu = true → hasLeft Eu 2 = true →
      isValidPair12 Eu.e10 Eu.e11 Eu.e12 Eu.e20 Eu.e21 Eu.e22 = true := by
  revert Eu; rw [forall_bgraph_iff]; decide
private lemma isCassaigneTree_case2Step (E1 : BGraph) (s10 s11 s12 : Bool) :
    isCassaigneTree E1 = true →
      isValidPair12 s10 s11 s12 (hasRight E1 0) (hasRight E1 1) (hasRight E1 2) = true →
      isCassaigneTree (case2Step E1 s10 s11 s12) = true := by
  revert E1 s10 s11 s12; rw [forall_bgraph_iff]; decide
private lemma isCassaigneTree_of_right_only_two (G : BGraph) :
    0 < gEdgeCard G → !hasRight G 0 = true → !hasRight G 1 = true →
      isCassaigneTree G = true := by revert G; rw [forall_bgraph_iff]; decide
private lemma isCassaigneTree_of_left_only_zero (G : BGraph) :
    0 < gEdgeCard G → !hasLeft G 1 = true → !hasLeft G 2 = true →
      isCassaigneTree G = true := by revert G; rw [forall_bgraph_iff]; decide
private lemma bCount3_le_and_eq {a₁ b₁ c₁ a₂ b₂ c₂ : Bool}
    (ha : a₁ = true → a₂ = true) (hb : b₁ = true → b₂ = true) (hc : c₁ = true → c₂ = true) :
    bCount3 a₁ b₁ c₁ ≤ bCount3 a₂ b₂ c₂ ∧
      (bCount3 a₁ b₁ c₁ = bCount3 a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> simp_all [bCount3]
private lemma bool_imp_true {a b : Bool} : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide
private lemma gLe_iff {G₁ G₂ : BGraph} :
    gLe G₁ G₂ = true ↔ ∀ a b : Fin 3, hasGEdge G₁ a b = true → hasGEdge G₂ a b = true := by
  rcases G₁; rcases G₂; simp only [gLe, Bool.and_eq_true, bool_imp_true, and_assoc]; constructor
  · intro h a b hab; fin_cases a <;> fin_cases b <;> simp_all [hasGEdge]
  · intro h; exact ⟨h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, h 2 0, h 2 1, h 2 2⟩
private lemma gEdgeCard_le_of_gLe {G₁ G₂ : BGraph} (h : gLe G₁ G₂ = true) :
    gEdgeCard G₁ ≤ gEdgeCard G₂ := by
  rw [gLe_iff] at h
  have r0 := (bCount3_le_and_eq (h 0 0) (h 0 1) (h 0 2)).1
  have r1 := (bCount3_le_and_eq (h 1 0) (h 1 1) (h 1 2)).1
  have r2 := (bCount3_le_and_eq (h 2 0) (h 2 1) (h 2 2)).1
  dsimp only [hasGEdge] at r0 r1 r2; dsimp only [gEdgeCard]; omega
private lemma eq_of_gLe_of_gEdgeCard {G₁ G₂ : BGraph} (hle : gLe G₁ G₂ = true)
    (hcard : gEdgeCard G₁ = gEdgeCard G₂) : G₁ = G₂ := by
  rw [gLe_iff] at hle
  rcases G₁ with ⟨e00₁, e01₁, e02₁, e10₁, e11₁, e12₁, e20₁, e21₁, e22₁⟩
  rcases G₂ with ⟨e00₂, e01₂, e02₂, e10₂, e11₂, e12₂, e20₂, e21₂, e22₂⟩
  have r0 := bCount3_le_and_eq (hle 0 0) (hle 0 1) (hle 0 2)
  have r1 := bCount3_le_and_eq (hle 1 0) (hle 1 1) (hle 1 2)
  have r2 := bCount3_le_and_eq (hle 2 0) (hle 2 1) (hle 2 2)
  dsimp only [hasGEdge] at r0 r1 r2; dsimp only [gEdgeCard] at hcard
  obtain ⟨h00, h01, h02⟩ := r0.2 (by omega)
  obtain ⟨h10, h11, h12⟩ := r1.2 (by omega)
  obtain ⟨h20, h21, h22⟩ := r2.2 (by omega)
  subst h00 h01 h02 h10 h11 h12 h20 h21 h22; rfl

end BGraph

/-! ### 3. Length-2 Automaton, Complexity at Lengths 1 and 2, and Extendability -/

section LengthTwoAutomaton

private noncomputable def extGraphOfLang (L : Language (Fin 3)) (w : Word3) : BGraph :=
  ofPredG fun a b ↦ @decide ([a] ++ w ++ [b] ∈ L) (Classical.propDecidable _)
private lemma hasGEdge_extGraphOfLang {L : Language (Fin 3)} {w : Word3} {a b : Fin 3} :
    hasGEdge (extGraphOfLang L w) a b = true ↔ [a] ++ w ++ [b] ∈ L := by
  rw [extGraphOfLang, hasGEdge_ofPredG, @decide_eq_true_iff _ (Classical.propDecidable _)]
private lemma bCount3_eq_card (x y z : Bool) : bCount3 x y z = (Finset.univ.filter fun j : Fin 3 ↦
    (match j with | 0 => x | 1 => y | 2 => z) = true).card := by
  cases x <;> cases y <;> cases z <;> decide
private lemma bCount3_eq_toNat (x y z : Bool) : bCount3 x y z = x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> decide
private lemma gEdgeCard_extGraphOfLang {L : Language (Fin 3)} {w : Word3} :
    gEdgeCard (extGraphOfLang L w) = (biExtensions L w).ncard := by
  set G := extGraphOfLang L w
  let S : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun q ↦ hasGEdge G q.1 q.2 = true
  have hS : (S : Set (Fin 3 × Fin 3)) = biExtensions L w := by
    ext ⟨a, b⟩; simp [S, mem_biExtensions_iff, hasGEdge_extGraphOfLang, G]
  rw [← hS, Set.ncard_coe_finset]; dsimp only [S]; rw [Finset.card_filter]
  have hrw : ∀ q : Fin 3 × Fin 3,
      (if hasGEdge G q.1 q.2 = true then 1 else 0) = (hasGEdge G q.1 q.2).toNat := fun q ↦ by
    cases hasGEdge G q.1 q.2 <;> rfl
  simp_rw [hrw]; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, hasGEdge]
  rw [gEdgeCard, bCount3_eq_toNat, bCount3_eq_toNat, bCount3_eq_toNat]
private lemma hasLeft_extGraphOfLang {L : Language (Fin 3)} (hext : L.IsExtendable)
    {w : Word3} {a : Fin 3} : hasLeft (extGraphOfLang L w) a = true ↔ a ∈ leftExtensions L w := by
  simp only [hasLeft, Bool.or_eq_true, hasGEdge_extGraphOfLang, mem_leftExtensions_iff]
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ((h | h) | h)
    exacts [L.append_right_mem h, L.append_right_mem h, L.append_right_mem h]
  · obtain ⟨b, hb⟩ := hext.2 ([a] ++ w) ha; rw [List.append_assoc] at hb
    rcases fin3_cases b with rfl | rfl | rfl <;> [exact Or.inl (Or.inl hb);
      exact Or.inl (Or.inr hb); exact Or.inr hb]
private lemma hasRight_extGraphOfLang {L : Language (Fin 3)} (hext : L.IsExtendable)
    {w : Word3} {b : Fin 3} : hasRight (extGraphOfLang L w) b = true ↔ b ∈ rightExtensions L w := by
  simp only [hasRight, Bool.or_eq_true, hasGEdge_extGraphOfLang, mem_rightExtensions_iff]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ((h | h) | h)
    exacts [L.append_left_mem (u := [0]) (by simpa [List.append_assoc] using h),
      L.append_left_mem (u := [1]) (by simpa [List.append_assoc] using h),
      L.append_left_mem (u := [2]) (by simpa [List.append_assoc] using h)]
  · obtain ⟨a, ha⟩ := hext.1 (w ++ [b]) hb; rw [← List.append_assoc] at ha
    rcases fin3_cases a with rfl | rfl | rfl <;> [exact Or.inl (Or.inl ha);
      exact Or.inl (Or.inr ha); exact Or.inr ha]
private lemma gLeftCard_extGraphOfLang {L : Language (Fin 3)} (hext : L.IsExtendable)
    {w : Word3} : gLeftCard (extGraphOfLang L w) = (leftExtensions L w).ncard := by
  let S : Finset (Fin 3) := Finset.univ.filter fun a : Fin 3 ↦ hasLeft (extGraphOfLang L w) a = true
  have hS : (S : Set (Fin 3)) = leftExtensions L w := by
    ext a; simp [S, hasLeft_extGraphOfLang hext]
  rw [← hS, Set.ncard_coe_finset, gLeftCard, bCount3_eq_card]
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
    rcases fin3_cases j with rfl | rfl | rfl <;> rfl)
private lemma gRightCard_extGraphOfLang {L : Language (Fin 3)} (hext : L.IsExtendable)
    {w : Word3} : gRightCard (extGraphOfLang L w) = (rightExtensions L w).ncard := by
  let S : Finset (Fin 3) :=
    Finset.univ.filter fun b : Fin 3 ↦ hasRight (extGraphOfLang L w) b = true
  have hS : (S : Set (Fin 3)) = rightExtensions L w := by
    ext b; simp [S, hasRight_extGraphOfLang hext]
  rw [← hS, Set.ncard_coe_finset, gRightCard, bCount3_eq_card]
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
    rcases fin3_cases j with rfl | rfl | rfl <;> rfl)
private lemma multiplicity_eq_zero_of_isCassaigneTree {L : Language (Fin 3)}
    (hext : L.IsExtendable) {w : Word3} (htree : isCassaigneTree (extGraphOfLang L w) = true) :
    multiplicity L w = 0 := by
  rw [multiplicity_def, ← gEdgeCard_extGraphOfLang, ← gLeftCard_extGraphOfLang hext,
    ← gRightCard_extGraphOfLang hext]
  simp only [isCassaigneTree, Bool.and_eq_true, beq_iff_eq] at htree; exact htree.1.1.1.2
private lemma factorComplexity_two_eq_gEdgeCard (L : Language (Fin 3)) :
    factorComplexity L 2 = gEdgeCard (extGraphOfLang L []) := by
  classical
  rw [factorComplexity_eq_card_languageFinset, gEdgeCard_extGraphOfLang]
  let S : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun q : Fin 3 × Fin 3 ↦ [q.1, q.2] ∈ L
  have hS : (S : Set (Fin 3 × Fin 3)) = biExtensions L [] := by
    ext ⟨a, b⟩; simp [S, mem_biExtensions_iff]
  rw [← hS, Set.ncard_coe_finset]; refine Finset.card_bij (fun w _ ↦ (w[0]!, w[1]!))
    (fun w hw ↦ by
      obtain ⟨hwL, hlen⟩ := mem_languageFinset_iff.1 hw
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> simp at hlen; simpa [S] using hwL)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [mem_languageFinset_iff] at hw₁ hw₂
      rcases w₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨_, _⟩⟩⟩ <;> simp at hw₁
      rcases w₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩ <;> simp at hw₂
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Prod.mk.injEq] at heq
      rw [heq.1, heq.2])
    (fun ⟨a, b⟩ hq ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨[a, b], mem_languageFinset_iff.2 ⟨hq, rfl⟩, rfl⟩)
private def pairInit : BGraph := ofPredG fun a b ↦ decide (a = 0 ∧ b = 2)
private def pairUniv : BGraph := ofPredG fun _ _ ↦ true
private def pairStep0 (G : BGraph) : BGraph := ofPredG fun a b ↦ match a, b with
  | 0, 2 => true | 1, 0 => G.e01 | 1, 1 => G.e00 | 1, 2 => G.e02
  | 2, 0 => G.e11 || G.e21 | 2, 1 => G.e10 || G.e20 | 2, 2 => G.e12 || G.e22 | _, _ => false
private def pairStep1 (G : BGraph) : BGraph := ofPredG fun a b ↦ match a, b with
  | 0, 0 => G.e00 || G.e01 | 0, 1 => G.e02 | 0, 2 => true
  | 1, 0 => G.e20 || G.e21 | 1, 1 => G.e22
  | 2, 0 => G.e10 || G.e11 | 2, 1 => G.e12 | _, _ => false
private def pairStep (b : Fin 2) (G : BGraph) : BGraph := if b = 0 then pairStep0 G else pairStep1 G
private lemma pairStep_mono (b : Fin 2) {G₁ G₂ : BGraph} (h : gLe G₁ G₂ = true) :
    gLe (pairStep b G₁) (pairStep b G₂) = true := by
  rw [gLe_iff] at h ⊢; rcases fin2_cases b with rfl | rfl <;> intro x y hx
  · rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
      simp only [pairStep, pairStep0, hasGEdge, ofPredG, Bool.or_eq_true, Fin.isValue,
        ite_true, Bool.false_eq_true] at hx ⊢
    · exact h 0 1 hx
    · exact h 0 0 hx
    · exact h 0 2 hx
    · rcases hx with hx | hx <;> [exact Or.inl (h 1 1 hx); exact Or.inr (h 2 1 hx)]
    · rcases hx with hx | hx <;> [exact Or.inl (h 1 0 hx); exact Or.inr (h 2 0 hx)]
    · rcases hx with hx | hx <;> [exact Or.inl (h 1 2 hx); exact Or.inr (h 2 2 hx)]
  · rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
      simp only [pairStep, pairStep1, hasGEdge, ofPredG, Bool.or_eq_true, Fin.isValue,
        ite_false, Bool.false_eq_true, one_ne_zero] at hx ⊢
    · rcases hx with hx | hx <;> [exact Or.inl (h 0 0 hx); exact Or.inr (h 0 1 hx)]
    · exact h 0 2 hx
    · rcases hx with hx | hx <;> [exact Or.inl (h 2 0 hx); exact Or.inr (h 2 1 hx)]
    · exact h 2 2 hx
    · rcases hx with hx | hx <;> [exact Or.inl (h 1 0 hx); exact Or.inr (h 1 1 hx)]
    · exact h 1 2 hx
private def mkBG (e00 e01 e02 e10 e11 e12 e20 e21 e22 : Bool) : BGraph :=
  ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩
private def g21 (s : Fin 21) : BGraph :=
  let T := true; let F := false
  match s.1 with
  | 0  => mkBG F F T F F F F F F | 1  => mkBG F F T F F T F F F | 2  => mkBG F T T F F F F F F
  | 3  => mkBG F F T F F T F F T | 4  => mkBG F T T F F F F T F | 5  => mkBG F F T T F T F F F
  | 6  => mkBG T T T F F F F F F | 7  => mkBG F T T F T F F T F | 8  => mkBG F F T T F T T F F
  | 9  => mkBG T T T T F F F F F | 10 => mkBG F F T F F T F T T | 11 => mkBG F T T F F F T T F
  | 12 => mkBG F F T T T T F F F | 13 => mkBG T T T T F F T F F | 14 => mkBG F T T T F F T T F
  | 15 => mkBG F F T T T T F T F | 16 => mkBG T T T F F F T F F | 17 => mkBG F F T F F T T F T
  | 18 => mkBG F T T T T F F T F | 19 => mkBG F F T T F T T T F | _  => mkBG F F T F F T T T T
private def next21 (s : Fin 21) (b : Fin 2) : Fin 21 := match s.1, b.1 with
  | 0,  0 => 1  | 0,  _ => 2  | 1,  0 => 3  | 1,  _ => 4  | 2,  0 => 5  | 2,  _ => 6
  | 3,  0 => 3  | 3,  _ => 7  | 4,  0 => 8  | 4,  _ => 9  | 5,  0 => 10 | 5,  _ => 11
  | 6,  0 => 12 | 6,  _ => 6  | 7,  0 => 8  | 7,  _ => 13 | 8,  0 => 10 | 8,  _ => 14
  | 9,  0 => 15 | 9,  _ => 16 | 10, 0 => 17 | 10, _ => 18 | 11, 0 => 19 | 11, _ => 9
  | 12, 0 => 20 | 12, _ => 11 | 13, 0 => 15 | 13, _ => 13 | 14, 0 => 19 | 14, _ => 13
  | 15, 0 => 20 | 15, _ => 14 | 16, 0 => 15 | 16, _ => 9  | 17, 0 => 10 | 17, _ => 18
  | 18, 0 => 19 | 18, _ => 13 | 19, 0 => 20 | 19, _ => 14 | _,  0 => 20 | _,  _ => 18
private def c0_21 (s : Fin 21) : Nat := match s.1 with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 0 | 7 => 2 | 8 => 2 | 9 => 1
  | 10 => 2 | 11 => 1 | 12 => 1 | 16 => 1 | _ => 2
private def c1_21 (s : Fin 21) : Nat := match s.1 with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 1 | 8 => 1 | 10 => 1
  | 17 => 1 | _ => 2
private def isPairTarget (G : BGraph) : Bool :=
  G == g21 13 || G == g21 14 || G == g21 15 || G == g21 18 || G == g21 19 || G == g21 20
private lemma pairStep_g21 (s : Fin 21) (b : Fin 2) :
    pairStep b (g21 s) = g21 (next21 s b) ∧
      c0_21 (next21 s b) = min 2 (c0_21 s + if b = 0 then 1 else 0) ∧
      c1_21 (next21 s b) = min 2 (c1_21 s + if b = 1 then 1 else 0) := by revert s b; decide
private lemma isPairTarget_of_c2 (s : Fin 21) :
    c0_21 s = 2 → c1_21 s = 2 → isPairTarget (g21 s) = true := by revert s; decide
private lemma isPairTarget_three_univ (b₀ b₁ b₂ : Fin 2) :
    isPairTarget (pairStep b₀ (pairStep b₁ (pairStep b₂ pairUniv))) = true := by
  revert b₀ b₁ b₂; decide
private lemma isPairTarget_props (G : BGraph) : isPairTarget G = true →
    gEdgeCard G = 5 ∧ isCassaigneTree G = true ∧
      hasLeft G 0 = true ∧ hasLeft G 1 = true ∧ hasLeft G 2 = true ∧
      hasRight G 0 = true ∧ hasRight G 1 = true ∧ hasRight G 2 = true := by
  simp only [isPairTarget, Bool.or_eq_true, beq_iff_eq]
  rintro (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
private lemma foldr_pairStep_pairInit (w : List (Fin 2)) :
    ∃ s : Fin 21, w.foldr pairStep pairInit = g21 s ∧
      c0_21 s = min 2 (w.count 0) ∧ c1_21 s = min 2 (w.count 1) := by
  induction w with
  | nil => exact ⟨0, rfl, rfl, rfl⟩
  | cons b w ih =>
    rcases ih with ⟨s, hs, h0, h1⟩; obtain ⟨hn, hc0, hc1⟩ := pairStep_g21 s b
    refine ⟨next21 s b, by simp [hs, hn], ?_, ?_⟩
    · rw [hc0, h0, List.count_cons]; rcases fin2_cases b with rfl | rfl <;> simp; omega
    · rw [hc1, h1, List.count_cons]; rcases fin2_cases b with rfl | rfl <;> simp; omega
private lemma two_infix_append {α : Type*} {a b : α} {xs ys : List α} (h : [a, b] <:+: xs ++ ys) :
    [a, b] <:+: xs ∨ [a, b] <:+: ys ∨ (xs.getLast? = some a ∧ ys.head? = some b) := by
  induction xs with
  | nil => exact Or.inr (Or.inl h)
  | cons x xs ih =>
    rcases h with ⟨p, q, hpq⟩; cases p with
    | nil =>
      simp only [List.nil_append] at hpq; cases xs with
      | nil => cases ys with
        | nil => simp at hpq
        | cons _ _ => simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpq
                      exact Or.inr (Or.inr ⟨by simp [hpq.1], by simp [hpq.2.1]⟩)
      | cons _ xs' => simp only [List.cons_append, List.cons.injEq] at hpq
                      exact Or.inl ⟨[], xs', by simp [hpq.1, hpq.2.1]⟩
    | cons _ zs =>
      simp only [List.cons_append, List.cons.injEq] at hpq
      rcases ih ⟨zs, q, hpq.2⟩ with h1 | h2 | ⟨hl, hh⟩
      exacts [Or.inl (h1.trans ⟨[x], [], by simp⟩), Or.inr (Or.inl h2),
        Or.inr (Or.inr ⟨by cases xs <;> simp_all, hh⟩)]
private lemma pair_infix_substWord {σ : Substitution (Fin 3)} (hσ : NonErasing σ)
    (v : Word3) (a b : Fin 3) :
    [a, b] <:+: substWord σ v ↔ (∃ c ∈ v, [a, b] <:+: σ c) ∨
      (∃ x y, [x, y] <:+: v ∧ (σ x).getLast? = some a ∧ (σ y).head? = some b) := by
  induction v with | nil => simp | cons x v' ih =>
    rw [substWord_cons]; refine ⟨fun h ↦ ?_, ?_⟩
    · rcases two_infix_append h with hx | hv | ⟨hl, hh⟩
      · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
      · rcases ih.1 hv with ⟨c, hc, hcab⟩ | ⟨u, w, huw, hu, hw⟩
        · exact Or.inl ⟨c, List.mem_cons_of_mem x hc, hcab⟩
        · exact Or.inr ⟨u, w, huw.trans ⟨[x], [], by simp⟩, hu, hw⟩
      · cases v' with | nil => simp at hh | cons y v'' =>
          rw [substWord_cons, List.head?_append_of_ne_nil _ (hσ y)] at hh
          exact Or.inr ⟨x, y, ⟨[], v'', by simp⟩, hl, hh⟩
    · rintro (⟨c, hc, hcab⟩ | ⟨u, w, huw, hu, hw⟩)
      · obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
        have hv : substWord σ (x :: v') = substWord σ p ++ σ c ++ substWord σ q := by
          rw [hpq, substWord_append, substWord_cons, List.append_assoc]
        rw [← substWord_cons, hv]
        exact hcab.trans ⟨substWord σ p, substWord σ q, by simp [List.append_assoc]⟩
      · rcases huw with ⟨p, q, hpq⟩
        have hv : substWord σ (x :: v') = substWord σ p ++ σ u ++ σ w ++ substWord σ q := by
          rw [← hpq, substWord_append, substWord_append, substWord_cons, substWord_singleton]
          simp [List.append_assoc]
        obtain ⟨p', hp'⟩ := List.getLast?_eq_some_iff.1 hu
        obtain ⟨q', hq'⟩ := List.head?_eq_some_iff.1 hw
        have hab : [a, b] <:+: σ u ++ σ w := ⟨p', q', by rw [hp', hq']; simp [List.append_assoc]⟩
        rw [← substWord_cons, hv]
        exact hab.trans ⟨substWord σ p, substWord σ q, by simp [List.append_assoc]⟩
private lemma pairStep0_edge_iff (G : BGraph) (a b : Fin 3) :
    hasGEdge (pairStep0 G) a b = true ↔ (a = 0 ∧ b = 2) ∨
      ∃ x y : Fin 3, hasGEdge G x y = true ∧ (cassaigneSubst0 x).getLast? = some a ∧
        (cassaigneSubst0 y).head? = some b := by revert G a b; rw [forall_bgraph_iff]; decide
private lemma pairStep1_edge_iff (G : BGraph) (a b : Fin 3) :
    hasGEdge (pairStep1 G) a b = true ↔ (a = 0 ∧ b = 2) ∨
      ∃ x y : Fin 3, hasGEdge G x y = true ∧ (cassaigneSubst1 x).getLast? = some a ∧
        (cassaigneSubst1 y).head? = some b := by revert G a b; rw [forall_bgraph_iff]; decide
private lemma extGraphOfLang_nil_step (seq : ℕ → Fin 2) (n : ℕ) :
    extGraphOfLang (cassaigneLangSeq seq n) [] =
      pairStep (seq n) (extGraphOfLang (cassaigneLangSeq seq (n + 1)) []) := by
  apply extG; intro a b; rw [Bool.eq_iff_iff, hasGEdge_extGraphOfLang]
  simp only [List.singleton_append]; rw [mem_cassaigneLangSeq_iff_factor_subst]
  have hinfix02 : ∀ p q : List (Fin 3), p ++ [a, b] ++ q = [0, 2] → a = 0 ∧ b = 2 := by
    intro p q hpq; cases p with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq; exact ⟨hpq.1,
      hpq.2.1⟩
    | cons _ _ => have hl := congrArg List.length hpq; simp at hl; omega
  have hmem02 : (a = 0 ∧ b = 2) ↔
      ∃ v ∈ cassaigneLangSeq seq (n + 1), ∃ c ∈ v, [a, b] <:+: cassaigneSubst (seq n) c := by
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨[1], letter_mem_cassaigneLangSeq seq (n + 1) 1, 1,
        List.mem_cons_self, ?_⟩; rcases fin2_cases (seq n) with h | h <;> simp [h]
    · rintro ⟨_, _, c, _, hcab⟩
      rcases fin2_cases (seq n) with h | h <;> rcases fin3_cases c with rfl | rfl | rfl <;>
        simp only [h, cassaigneSubst_zero, cassaigneSubst_one, cassaigneSubst0_zero,
          cassaigneSubst0_one, cassaigneSubst0_two, cassaigneSubst1_zero, cassaigneSubst1_one,
          cassaigneSubst1_two] at hcab
      all_goals
        rcases hcab with ⟨p, q, hpq⟩
        first | exact hinfix02 p q hpq | (have hl := congrArg List.length hpq; simp at hl; omega)
  have hiff : (∃ v ∈ cassaigneLangSeq seq (n + 1),
      [a, b] <:+: substWord (cassaigneSubst (seq n)) v) ↔
      (a = 0 ∧ b = 2) ∨ ∃ x y, [x, y] ∈ cassaigneLangSeq seq (n + 1) ∧
        (cassaigneSubst (seq n) x).getLast? = some a ∧
        (cassaigneSubst (seq n) y).head? = some b := by
    simp only [pair_infix_substWord (cassaigneSubst_nonErasing (seq n))]; constructor
    · rintro ⟨v, hv, h1 | ⟨x, y, hxy, hx, hy⟩⟩
      · exact Or.inl (hmem02.2 ⟨v, hv, h1⟩)
      · exact Or.inr ⟨x, y, (cassaigneLangSeq seq (n + 1)).isFactor_mem hxy hv, hx, hy⟩
    · rintro (h1 | ⟨x, y, hxy, hx, hy⟩)
      · obtain ⟨v, hv, hc⟩ := hmem02.1 h1; exact ⟨v, hv, Or.inl hc⟩
      · exact ⟨[x, y], hxy, Or.inr ⟨x, y, List.infix_rfl, hx, hy⟩⟩
  rw [hiff]
  have hsub_eq : ∀ x y : Fin 3,
      hasGEdge (extGraphOfLang (cassaigneLangSeq seq (n + 1)) []) x y = true ↔
        [x, y] ∈ cassaigneLangSeq seq (n + 1) := fun x y ↦ by
    rw [hasGEdge_extGraphOfLang, List.append_nil, List.singleton_append]
  simp_rw [← hsub_eq]; rcases fin2_cases (seq n) with h0 | h1
  · simp only [h0, cassaigneSubst_zero, pairStep, ↓reduceIte]; exact (pairStep0_edge_iff _ a b).symm
  · rw [h1, cassaigneSubst_one, pairStep, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    exact (pairStep1_edge_iff _ a b).symm
private lemma isPairTarget_extGraphOfLang_nil {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n : ℕ) :
    isPairTarget (extGraphOfLang (cassaigneLangSeq seq n) []) = true := by
  obtain ⟨n1, hn1, hs1⟩ := hz (n + 3); obtain ⟨n2, hn2, hs2⟩ := hz (n1 + 1)
  obtain ⟨m1, hm1, ho1⟩ := ho (n2 + 1); obtain ⟨m2, hm2, ho2⟩ := ho (m1 + 1)
  set N := m2 + 1; have hlen : 3 ≤ N - n := by omega
  let w : List (Fin 2) := (List.range (N - n)).map fun k ↦ seq (n + k)
  have hG : ∀ k, extGraphOfLang (cassaigneLangSeq seq n) [] =
      ((List.range k).map fun i ↦ seq (n + i)).foldr pairStep
        (extGraphOfLang (cassaigneLangSeq seq (n + k)) []) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
        List.foldr_cons, List.foldr_nil, ← Nat.add_assoc, ← extGraphOfLang_nil_step, ih]
  have hGn : extGraphOfLang (cassaigneLangSeq seq n) [] =
      w.foldr pairStep (extGraphOfLang (cassaigneLangSeq seq N) []) := by
    have h := hG (N - n); rwa [Nat.add_sub_cancel' (by omega)] at h
  have hfold_mono : ∀ (l : List (Fin 2)) {G₁ G₂ : BGraph},
      gLe G₁ G₂ = true → gLe (l.foldr pairStep G₁) (l.foldr pairStep G₂) = true := fun l ↦ by
    induction l with | nil => exact fun h ↦ h | cons b _ ih => exact fun h ↦ pairStep_mono b (ih h)
  have hinit_le : gLe pairInit (extGraphOfLang (cassaigneLangSeq seq N) []) = true := by
    rw [gLe_iff]; intro a b hab
    have h02 : a = 0 ∧ b = 2 := by simpa [pairInit, hasGEdge_ofPredG] using hab
    rw [hasGEdge_extGraphOfLang, h02.1, h02.2]; refine ⟨1, 1, [], [], ?_⟩
    rw [codingSubst_one, Nat.add_zero]; rcases fin2_cases (seq N) with h | h <;> simp [h]
  have hle_univ : ∀ G : BGraph, gLe G pairUniv = true := fun G ↦ by
    rw [gLe_iff]; intro a b _; simp [pairUniv, hasGEdge_ofPredG]
  obtain ⟨s, hs_eq, hc0, hc1⟩ := foldr_pairStep_pairInit w
  have htwo : ∀ (l : List (Fin 2)) (x : Fin 2) (i j : ℕ), i < j → (hi : i < l.length) →
      (hj : j < l.length) → l[i] = x → l[j] = x → 2 ≤ l.count x := by
    intro l x i j hij hi hj hix hjx; induction l generalizing i j with
    | nil => simp at hi | cons a l ih => cases i with
      | zero => cases j with | zero => omega | succ j =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hix hjx
          have h1 : 1 ≤ l.count x := List.count_pos_iff.mpr (hjx ▸ List.getElem_mem _)
          rw [List.count_cons, hix, beq_self_eq_true, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          omega
      | succ i => cases j with | zero => omega | succ j =>
          have h2 := ih i j (by omega) (by simpa using hi) (by simpa using hj)
            (by simpa using hix) (by simpa using hjx)
          rw [List.count_cons]; omega
  have hw0 : 2 ≤ w.count 0 := htwo w 0 (n1 - n) (n2 - n) (by omega) (by simp [w]; omega)
    (by simp [w]; omega) (by simp [w, show n + (n1 - n) = n1 by omega, hs1])
    (by simp [w, show n + (n2 - n) = n2 by omega, hs2])
  have hw1 : 2 ≤ w.count 1 := htwo w 1 (m1 - n) (m2 - n) (by omega) (by simp [w]; omega)
    (by simp [w]; omega) (by simp [w, show n + (m1 - n) = m1 by omega, ho1])
    (by simp [w, show n + (m2 - n) = m2 by omega, ho2])
  set G := extGraphOfLang (cassaigneLangSeq seq n) []; set L_lo := w.foldr pairStep pairInit
  have hLlo_targ : isPairTarget L_lo = true :=
    hs_eq ▸ isPairTarget_of_c2 s (by rw [hc0]; omega) (by rw [hc1]; omega)
  have hLlo_le : gLe L_lo G = true := hGn ▸ hfold_mono w hinit_le
  rcases (show ∃ b₀ b₁ b₂ w', w = b₀ :: b₁ :: b₂ :: w' from by
    have hwl : 3 ≤ w.length := by simp only [w, List.length_map, List.length_range]; exact hlen
    rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, w'⟩⟩⟩ <;> simp at hwl
    exact ⟨b₀, b₁, b₂, w', rfl⟩) with ⟨b₀, b₁, b₂, w', hw_eq⟩
  set L_hi := pairStep b₀ (pairStep b₁ (pairStep b₂ pairUniv))
  have hle_Lhi : gLe G L_hi = true := by
    rw [hGn, hw_eq, List.foldr_cons, List.foldr_cons, List.foldr_cons]
    exact pairStep_mono b₀ (pairStep_mono b₁ (pairStep_mono b₂ (hle_univ _)))
  have hcard_eq : gEdgeCard L_lo = gEdgeCard G := by
    have h1 := gEdgeCard_le_of_gLe hLlo_le; have h2 := gEdgeCard_le_of_gLe hle_Lhi
    have hc1 := (isPairTarget_props L_lo hLlo_targ).1
    have hc2 := (isPairTarget_props L_hi (isPairTarget_three_univ b₀ b₁ b₂)).1; omega
  rw [← eq_of_gLe_of_gEdgeCard hLlo_le hcard_eq]; exact hLlo_targ

theorem factorComplexity_cassaigneLangSeq_one (seq : ℕ → Fin 2) (n : ℕ) :
    factorComplexity (cassaigneLangSeq seq n) 1 = 3 := by
  classical
  rw [factorComplexity_eq_card_languageFinset]
  have heq : languageFinset (cassaigneLangSeq seq n) 1 =
      (Finset.univ : Finset (Fin 3)).image (fun c : Fin 3 ↦ [c]) := by
    ext w; simp only [mem_languageFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hl⟩ ↦ by rcases w with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp at hl; exact ⟨c, rfl⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ ⟨letter_mem_cassaigneLangSeq seq n c, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_univ,
    Fintype.card_fin]

theorem factorComplexity_cassaigneLangSeq_two {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n : ℕ) :
    factorComplexity (cassaigneLangSeq seq n) 2 = 5 := by
  rw [factorComplexity_two_eq_gEdgeCard]
  exact (isPairTarget_props _ (isPairTarget_extGraphOfLang_nil hz ho n)).1
private lemma isCassaigneTree_extGraph_nil {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n : ℕ) :
    isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) []) = true :=
  (isPairTarget_props _ (isPairTarget_extGraphOfLang_nil hz ho n)).2.1
private lemma exists_left_right_pair_cassaigne {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n : ℕ) (c : Fin 3) :
    (∃ a : Fin 3, [a, c] ∈ cassaigneLangSeq seq n) ∧
      (∃ b : Fin 3, [c, b] ∈ cassaigneLangSeq seq n) := by
  have hp := isPairTarget_props _ (isPairTarget_extGraphOfLang_nil hz ho n)
  have hr : hasRight (extGraphOfLang (cassaigneLangSeq seq n) []) c = true := by
    rcases fin3_cases c with rfl | rfl | rfl <;>
      first | exact hp.2.2.2.2.2.1 | exact hp.2.2.2.2.2.2.1 | exact hp.2.2.2.2.2.2.2
  have hl : hasLeft (extGraphOfLang (cassaigneLangSeq seq n) []) c = true := by
    rcases fin3_cases c with rfl | rfl | rfl <;>
      first | exact hp.2.2.1 | exact hp.2.2.2.1 | exact hp.2.2.2.2.1
  simp only [hasRight, hasLeft, Bool.or_eq_true, hasGEdge_extGraphOfLang,
    List.singleton_append] at hr hl
  refine ⟨?_, ?_⟩ <;> [rcases hr with (h | h) | h; rcases hl with (h | h) | h] <;> exact ⟨_, h⟩

theorem cassaigneLangSeq_isExtendable {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n : ℕ) :
    (cassaigneLangSeq seq n).IsExtendable := by
  have hshift : ∀ m c, codingSubst (fun r ↦ cassaigneSubst (seq (n + r))) m c ≠ [] := fun m ↦ by
    induction m with
    | zero => intro c; rw [codingSubst_zero]; exact List.cons_ne_nil c []
    | succ m ih =>
      intro c; rw [codingSubst_succ, compSubst_apply]
      cases hv : cassaigneSubst (seq (n + m)) c with
      | nil => exact absurd hv (cassaigneSubst_nonErasing (seq (n + m)) c)
      | cons x _ => rw [substWord_cons]; exact List.append_ne_nil_of_left_ne_nil (ih x) _
  have hcomp_eq : ∀ m m' d, substWord (codingSubst (fun r ↦ cassaigneSubst (seq (n + r))) m)
      (codingSubst (fun r ↦ cassaigneSubst (seq (n + m + r))) m' d) =
      codingSubst (fun r ↦ cassaigneSubst (seq (n + r))) (m + m') d := fun m m' d ↦ by
    rw [codingSubst_shift, compSubst_apply]; simp only [Nat.add_assoc]
  refine ⟨fun w ⟨m, c, p, q, hpq⟩ ↦ ?_, fun w ⟨m, c, p, q, hpq⟩ ↦ ?_⟩
  · cases hp : p.reverse with
    | cons a p' =>
      have hp_eq : p = p'.reverse ++ [a] := by
        simpa [List.reverse_cons] using congrArg List.reverse hp
      exact ⟨a, m, c, p'.reverse, q, by simpa [hp_eq, List.append_assoc] using hpq⟩
    | nil =>
      rw [List.reverse_eq_nil_iff.1 hp, List.nil_append] at hpq
      obtain ⟨a, m', d, p', q', hpq'⟩ := (exists_left_right_pair_cassaigne hz ho (n + m) c).1
      let σm := codingSubst (fun r ↦ cassaigneSubst (seq (n + r))) m
      have hsub := congrArg (substWord σm) hpq'
      rw [substWord_append, substWord_append, substWord_cons, substWord_singleton] at hsub
      obtain ⟨r, x, hrx⟩ : ∃ r x, σm a = r ++ [x] := by
        cases hrev : (σm a).reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.1 hrev) (hshift m a)
        | cons x r =>
          exact ⟨r.reverse, x, by simpa [List.reverse_cons] using congrArg List.reverse hrev⟩
      refine ⟨x, m + m', d, substWord σm p' ++ r, q ++ substWord σm q', ?_⟩
      rw [← hcomp_eq m m' d, ← hsub, hrx]; dsimp only [σm]; rw [← hpq]; simp [List.append_assoc]
  · cases hq : q with
    | cons b q' => exact ⟨b, m, c, p, q', by simpa [hq, List.append_assoc] using hpq⟩
    | nil =>
      rw [hq, List.append_nil] at hpq
      obtain ⟨b, m', d, p', q', hpq'⟩ := (exists_left_right_pair_cassaigne hz ho (n + m) c).2
      let σm := codingSubst (fun r ↦ cassaigneSubst (seq (n + r))) m
      have hsub := congrArg (substWord σm) hpq'
      rw [substWord_append, substWord_append, substWord_cons, substWord_singleton] at hsub
      cases hbl : σm b with
      | nil => exact absurd hbl (hshift m b)
      | cons y r =>
        refine ⟨y, m + m', d, substWord σm p' ++ p, r ++ substWord σm q', ?_⟩
        rw [← hcomp_eq m m' d, ← hsub, hbl]; dsimp only [σm]; rw [← hpq]; simp [List.append_assoc]

end LengthTwoAutomaton

/-! ### 4. Tree Preservation and Exact Factor Complexity `2n + 1` -/

section TreePreservation
private lemma cassaigneSubst0_ne_nil (x : Fin 3) : cassaigneSubst0 x ≠ [] := by
  fin_cases x <;> decide
private lemma zero_followed_by_two_subst0 :
    ∀ {v p q : Word3}, p ++ [0] ++ q = substWord cassaigneSubst0 v → q.head? = some 2 := by
  intro v; induction v with
  | nil => intro p q hpq; have h := congrArg List.length hpq; simp at h
  | cons x v ih =>
    intro p q hpq; rw [substWord_cons] at hpq; rcases fin3_cases x with rfl | rfl | rfl
    · cases p with | nil => simp at hpq | cons _ p' =>
        simp only [cassaigneSubst0_zero, List.cons_append, List.cons.injEq] at hpq; exact ih hpq.2
    · rw [cassaigneSubst0_one] at hpq; cases p with
      | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
               rw [hpq.2]; cases substWord cassaigneSubst0 v <;> rfl
      | cons _ p' => cases p' with | nil => simp at hpq | cons _ p'' =>
        simp only [List.cons_append, List.cons.injEq] at hpq; exact ih hpq.2.2
    · cases p with | nil => simp at hpq | cons _ p' =>
        simp only [cassaigneSubst0_two, List.cons_append, List.cons.injEq] at hpq; exact ih hpq.2
private lemma prefix_split_subst0 :
    ∀ {v w q : Word3}, w ++ q = substWord cassaigneSubst0 v → w.getLast? ≠ some 0 →
      ∃ v₁ v₂ : Word3, v = v₁ ++ v₂ ∧
        w = substWord cassaigneSubst0 v₁ ∧ q = substWord cassaigneSubst0 v₂ := by
  intro v; induction v with
  | nil => intro w q hw _; rw [substWord_nil, List.append_eq_nil_iff] at hw; exact ⟨[], [], rfl, hw⟩
  | cons x v ih =>
    intro w q hw hlast; cases w with
    | nil => exact ⟨[], x :: v, rfl, rfl, by simpa using hw⟩
    | cons c w' =>
      rw [substWord_cons] at hw
      have hlast' : w'.getLast? ≠ some 0 := by
        cases w' with | nil => simp | cons d w'' => simpa [List.getLast?_cons_cons] using hlast
      rcases fin3_cases x with rfl | rfl | rfl
      · simp only [cassaigneSubst0_zero, List.cons_append, List.nil_append, List.cons.injEq] at hw
        obtain ⟨v₁, v₂, rfl, hv1, hv2⟩ := ih hw.2 hlast'
        exact ⟨0 :: v₁, v₂, rfl, by rw [substWord_cons, cassaigneSubst0_zero, hw.1, hv1]; rfl, hv2⟩
      · simp only [cassaigneSubst0_one, List.cons_append, List.cons.injEq] at hw
        cases w' with | nil => simp [hw.1] at hlast | cons d w'' =>
          simp only [List.cons_append, List.cons.injEq] at hw
          have hlast'' : w''.getLast? ≠ some 0 := by
            cases w'' with | nil => simp | cons _ _ => simpa [List.getLast?_cons_cons] using hlast'
          obtain ⟨v₁, v₂, rfl, hv1, hv2⟩ := ih hw.2.2 hlast''
          exact ⟨1 :: v₁, v₂, rfl,
            by rw [substWord_cons, cassaigneSubst0_one, hw.1, hw.2.1, hv1]; rfl, hv2⟩
      · simp only [cassaigneSubst0_two, List.cons_append, List.nil_append, List.cons.injEq] at hw
        obtain ⟨v₁, v₂, rfl, hv1, hv2⟩ := ih hw.2 hlast'
        exact ⟨2 :: v₁, v₂, rfl, by rw [substWord_cons, cassaigneSubst0_two, hw.1, hv1]; rfl, hv2⟩
private lemma infix_split_subst0 :
    ∀ {v p w q : Word3}, p ++ w ++ q = substWord cassaigneSubst0 v →
      w ≠ [] → w.head? ≠ some 2 → w.getLast? ≠ some 0 →
      ∃ v₁ v₂ v₃ : Word3, v = v₁ ++ v₂ ++ v₃ ∧ p = substWord cassaigneSubst0 v₁ ∧
        w = substWord cassaigneSubst0 v₂ ∧ q = substWord cassaigneSubst0 v₃ := by
  intro v; induction v with
  | nil => intro p w q hp hne _ _; have h := congrArg List.length hp
           simp only [List.length_append, substWord_nil, List.length_nil] at h
           exact absurd (List.length_eq_zero_iff.1 (by omega)) hne
  | cons x v ih =>
    intro p w q hp hne hhead hlast; cases p with
    | nil => rw [List.nil_append] at hp; obtain ⟨v₂, v₃, hv_eq, hv2, hv3⟩ :=
        prefix_split_subst0 hp hlast; exact ⟨[], v₂, v₃, hv_eq, rfl, hv2, hv3⟩
    | cons a p' =>
      rw [substWord_cons] at hp; rcases fin3_cases x with rfl | rfl | rfl
      · simp only [cassaigneSubst0_zero, List.cons_append, List.nil_append, List.cons.injEq] at hp
        obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3⟩ := ih hp.2 hne hhead hlast
        exact ⟨0 :: v₁, v₂, v₃, rfl,
          by rw [substWord_cons, cassaigneSubst0_zero, hp.1, hv1]; rfl, hv2, hv3⟩
      · simp only [cassaigneSubst0_one, List.cons_append, List.cons.injEq] at hp; cases p' with
        | nil => simp only [List.nil_append] at hp; cases w with
          | nil => exact absurd rfl hne
          | cons b w' => simp only [List.cons_append, List.cons.injEq] at hp
                         exact absurd hp.2.1 (by simpa using hhead)
        | cons a' p'' =>
          simp only [List.cons_append, List.cons.injEq] at hp
          obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3⟩ := ih hp.2.2 hne hhead hlast
          exact ⟨1 :: v₁, v₂, v₃, rfl,
            by rw [substWord_cons, cassaigneSubst0_one, hp.1, hp.2.1, hv1]; rfl, hv2, hv3⟩
      · simp only [cassaigneSubst0_two, List.cons_append, List.nil_append, List.cons.injEq] at hp
        obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3⟩ := ih hp.2 hne hhead hlast
        exact ⟨2 :: v₁, v₂, v₃, rfl,
          by rw [substWord_cons, cassaigneSubst0_two, hp.1, hv1]; rfl, hv2, hv3⟩
private lemma split_after_two_subst0 :
    ∀ {v p w' q : Word3}, p ++ [2] ++ w' ++ q = substWord cassaigneSubst0 v →
      w'.getLast? ≠ some 0 →
      ∃ v₁ v₂ v₃ : Word3, v = v₁ ++ v₂ ++ v₃ ∧ p ++ [2] = substWord cassaigneSubst0 v₁ ∧
        w' = substWord cassaigneSubst0 v₂ ∧ q = substWord cassaigneSubst0 v₃ := by
  intro v; induction v with
  | nil => intro p w' q hp _; have h := congrArg List.length hp; simp at h
  | cons x v ih =>
    intro p w' q hp hlast; rw [substWord_cons] at hp; rcases fin3_cases x with rfl | rfl | rfl
    · rw [cassaigneSubst0_zero] at hp; cases p with | nil => simp at hp | cons a p' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
        obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3⟩ := ih hp.2 hlast
        exact ⟨0 :: v₁, v₂, v₃, rfl,
          by rw [List.cons_append, substWord_cons, cassaigneSubst0_zero, hp.1, hv1]; rfl, hv2, hv3⟩
    · rw [cassaigneSubst0_one] at hp; cases p with | nil => simp at hp | cons a p' => cases p' with
        | nil => simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
                 obtain ⟨v₂, v₃, rfl, hv2, hv3⟩ := prefix_split_subst0 hp.2.2 hlast
                 exact ⟨[1], v₂, v₃, rfl,
                   by rw [hp.1, substWord_singleton, cassaigneSubst0_one]; rfl, hv2, hv3⟩
        | cons a' p'' =>
          simp only [List.cons_append, List.cons.injEq] at hp
          obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3⟩ := ih hp.2.2 hlast
          exact ⟨1 :: v₁, v₂, v₃, rfl, by rw [List.cons_append, List.cons_append,
            substWord_cons, cassaigneSubst0_one, hp.1, hp.2.1, hv1]; rfl, hv2, hv3⟩
    · rw [cassaigneSubst0_two] at hp; cases p with
      | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hp
               obtain ⟨v₂, v₃, rfl, hv2, hv3⟩ := prefix_split_subst0 hp.2 hlast
               exact ⟨[2], v₂, v₃, rfl, rfl, hv2, hv3⟩
      | cons a p' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
        obtain ⟨v₁, v₂, v₃, rfl, hv1, hv2, hv3⟩ := ih hp.2 hlast
        exact ⟨2 :: v₁, v₂, v₃, rfl,
          by rw [List.cons_append, substWord_cons, cassaigneSubst0_two, hp.1, hv1]; rfl, hv2, hv3⟩
private lemma substWord_cassaigneSubst0_inj : Function.Injective (substWord cassaigneSubst0) := by
  intro u₁ u₂ h; induction u₁ generalizing u₂ with
  | nil => cases u₂ with | nil => rfl | cons b _ =>
      have hl := congrArg List.length h; have hb :=
        List.length_pos_iff.mpr (cassaigneSubst0_ne_nil b)
      rw [substWord_nil, substWord_cons, List.length_nil, List.length_append] at hl; omega
  | cons a u₁ ih => cases u₂ with
    | nil => have hl := congrArg List.length h; have ha :=
      List.length_pos_iff.mpr (cassaigneSubst0_ne_nil a)
             rw [substWord_cons, substWord_nil, List.length_append, List.length_nil] at hl; omega
    | cons b u₂ =>
      rw [substWord_cons, substWord_cons] at h
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp only [cassaigneSubst0_zero, cassaigneSubst0_one, cassaigneSubst0_two,
          List.cons_append, List.nil_append, List.cons.injEq] at h <;>
        first | exact congrArg (0 :: ·) (ih h.2) | exact congrArg (1 :: ·) (ih h.2.2) |
          exact congrArg (2 :: ·) (ih h.2) | exact absurd h.1 (by decide)
private lemma cassaigneSubst0_last_iff (x a : Fin 3) :
    (cassaigneSubst0 x).getLast? = some a ↔ (a = 1 ∧ x = 0) ∨ (a = 2 ∧ (x = 1 ∨ x = 2)) := by
  fin_cases x <;> fin_cases a <;> decide
private lemma cassaigneSubst0_head_iff (y b : Fin 3) :
    (cassaigneSubst0 y).head? = some b ↔ y = perm01F3 b := by fin_cases y <;> fin_cases b <;> decide
private lemma length_le_subst0 (u : Word3) : u.length ≤ (substWord cassaigneSubst0 u).length := by
  induction u with | nil => simp | cons x _ ih =>
    have hpos := List.length_pos_iff.mpr (cassaigneSubst0_ne_nil x)
    rw [List.length_cons, substWord_cons, List.length_append]; omega
private lemma length_subst0_strict_of_one_mem {u : Word3} (h1 : (1 : Fin 3) ∈ u) :
    u.length < (substWord cassaigneSubst0 u).length := by
  induction u with | nil => simp at h1 | cons x u ih =>
    rw [List.length_cons, substWord_cons, List.length_append]; have hle := length_le_subst0 u
    rcases List.mem_cons.1 h1 with rfl | hx
    · rw [cassaigneSubst0_one, List.length_cons, List.length_singleton]; omega
    · have hpos := List.length_pos_iff.mpr (cassaigneSubst0_ne_nil x); have := ih hx; omega
private lemma mem_zero_of_length_eq_subst0 {u : Word3}
    (hlen : u.length = (substWord cassaigneSubst0 u).length)
    (hrep : u ≠ List.replicate u.length 2) : (0 : Fin 3) ∈ u := by
  by_contra h0
  have h1 : (1 : Fin 3) ∉ u := fun hm ↦ Nat.ne_of_lt (length_subst0_strict_of_one_mem hm) hlen
  apply hrep; apply List.ext_getElem (by simp); intro i hi1 _; rw [List.getElem_replicate]
  rcases fin3_cases u[i] with h | h | h
  · exact absurd (h ▸ List.getElem_mem hi1) h0
  · exact absurd (h ▸ List.getElem_mem hi1) h1
  · exact h
private lemma not_mem_zero_subst0_of_not_mem_one {u : Word3} (h1 : (1 : Fin 3) ∉ u) :
    (0 : Fin 3) ∉ substWord cassaigneSubst0 u := by
  induction u with | nil => simp | cons x xs ih =>
    rw [substWord_cons, List.mem_append]; rintro (hx | hxs)
    · rcases fin3_cases x with rfl | rfl | rfl <;> simp_all
    · exact ih (fun hm ↦ h1 (List.mem_cons_of_mem x hm)) hxs
private lemma subst0_replicate_two (k : ℕ) :
    substWord cassaigneSubst0 (List.replicate k 2) = List.replicate k 2 := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, substWord_cons, cassaigneSubst0_two, ih]; rfl
private lemma pos_gEdgeCard_of_ext {L : Language (Fin 3)} (hext : L.IsExtendable) {w : Word3}
    (hw : w ∈ L) : 0 < gEdgeCard (extGraphOfLang L w) := by
  obtain ⟨a₀, ha₀⟩ := hext.1 w hw; obtain ⟨b₀, hb₀⟩ := hext.2 ([a₀] ++ w) ha₀
  have hne : (biExtensions L w).Nonempty :=
    ⟨(a₀, b₀), by simpa only [mem_biExtensions_iff, List.append_assoc] using hb₀⟩
  rw [gEdgeCard_extGraphOfLang]; exact hne.ncard_pos
private lemma extGraphOfLang_zero_end {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq)
    {n : ℕ} (hseq : seq n = 0) {w : Word3} (hw : w ∈ cassaigneLangSeq seq n)
    (hlast : w.getLast? = some 0) :
    isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) w) = true := by
  have hpos := pos_gEdgeCard_of_ext (cassaigneLangSeq_isExtendable hz ho n) hw
  have honly2 : ∀ a b : Fin 3,
      hasGEdge (extGraphOfLang (cassaigneLangSeq seq n) w) a b = true → b = 2 := by
    intro a b hab; rw [hasGEdge_extGraphOfLang, mem_cassaigneLangSeq_iff_factor_subst] at hab
    obtain ⟨v, _, p, q, hpq⟩ := hab; rw [hseq, cassaigneSubst_zero] at hpq
    obtain ⟨w', rfl⟩ : ∃ w', w = w' ++ [0] := by
      rcases List.eq_nil_or_concat w with rfl | ⟨w', c, rfl⟩
      · simp at hlast
      · rw [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hlast
        exact ⟨w', by rw [List.concat_eq_append, hlast]⟩
    have hhead := zero_followed_by_two_subst0
      (show (p ++ [a] ++ w') ++ [0] ++ ([b] ++ q) = substWord cassaigneSubst0 v by
        simpa only [List.append_assoc] using hpq)
    simpa only [List.cons_append, List.head?_cons, Option.some.injEq] using hhead
  have hr : ∀ b : Fin 3, b ≠ 2 →
      (!hasRight (extGraphOfLang (cassaigneLangSeq seq n) w) b) = true := fun b hb ↦ by
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h; simp only [hasRight, Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact hb (honly2 _ b h)
  exact isCassaigneTree_of_right_only_two _ hpos (hr 0 (by decide)) (hr 1 (by decide))
private lemma dualGraph13_extGraphOfLang (seq : ℕ → Fin 2) (n : ℕ) (w : Word3) :
    extGraphOfLang (cassaigneLangSeq seq n) w =
      dualGraph13 (extGraphOfLang (cassaigneLangSeq (fun m ↦ 1 - seq m) n)
        (w.reverse.map ⇑perm13)) := by
  apply extG; intro a b
  rw [dualGraph13, hasGEdge_ofPredG, Bool.eq_iff_iff, hasGEdge_extGraphOfLang,
    hasGEdge_extGraphOfLang, ← permLanguage_revLanguage_cassaigneLangSeq,
    mem_permLanguage_iff, mem_revLanguage_iff]
  have hp13 : ∀ x : Fin 3, perm13⁻¹ (perm13 x) = x := fun x ↦ by simp
  rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.map_map,
    hp13, hp13, show (⇑(perm13⁻¹) ∘ ⇑perm13) = id from funext hp13, List.map_id,
    List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
    List.reverse_reverse, List.append_assoc]
private lemma mem_dual_cassaigneLangSeq_iff {seq : ℕ → Fin 2} {n : ℕ} {w : Word3} :
    w.reverse.map ⇑perm13 ∈ cassaigneLangSeq (fun m ↦ 1 - seq m) n ↔
      w ∈ cassaigneLangSeq seq n := by
  rw [← permLanguage_revLanguage_cassaigneLangSeq, mem_permLanguage_iff, mem_revLanguage_iff,
    List.map_map, show (⇑(perm13⁻¹) ∘ ⇑perm13) = id from funext fun x ↦ by simp,
    List.map_id, List.reverse_reverse]
private lemma factor_subst0_mem {seq : ℕ → Fin 2} {n : ℕ} (hseq : seq n = 0)
    {x : Fin 3} {u : Word3} {a b : Fin 3} (p : Word3) (hx : cassaigneSubst0 x = p ++ [a])
    (hm : [x] ++ u ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1)) :
    [a] ++ substWord cassaigneSubst0 u ++ [b] ∈ cassaigneLangSeq seq n := by
  have hsub : substWord cassaigneSubst0 ([x] ++ u ++ [perm01F3 b]) ∈ cassaigneLangSeq seq n := by
    rw [← cassaigneSubst_zero, ← hseq]; exact substWord_cassaigneSubst_mem hm
  obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 ((cassaigneSubst0_head_iff (perm01F3 b) b).2 rfl)
  rw [substWord_append, substWord_append, substWord_singleton, substWord_singleton, hx, hr] at hsub
  exact (cassaigneLangSeq seq n).isFactor_mem
    ⟨p, r, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩ hsub
private lemma subst0_tail_extract {p : Word3} {a : Fin 3} {u₁ : Word3}
    (h : p ++ [a] = substWord cassaigneSubst0 u₁) :
    ∃ u₁' x, u₁ = u₁' ++ [x] ∧ (cassaigneSubst0 x).getLast? = some a := by
  rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₁', x, rfl⟩
  · simp at h
  · rw [List.concat_eq_append, substWord_append, substWord_singleton] at h
    have h1 := congrArg List.getLast? h.symm
    rw [List.getLast?_append_of_ne_nil _ (cassaigneSubst0_ne_nil x), List.getLast?_concat] at h1
    exact ⟨u₁', x, List.concat_eq_append, h1⟩
private lemma subst0_head_extract {q : Word3} {b : Fin 3} {u₃ : Word3}
    (h : [b] ++ q = substWord cassaigneSubst0 u₃) : ∃ u₃', u₃ = perm01F3 b :: u₃' := by
  cases u₃ with | nil => simp at h | cons y u₃' =>
    rw [substWord_cons] at h
    have hy : (cassaigneSubst0 y).head? = some b := by
      simpa [List.head?_append_of_ne_nil _ (cassaigneSubst0_ne_nil y)] using
        congrArg List.head? h.symm
    exact ⟨u₃', ((cassaigneSubst0_head_iff y b).1 hy) ▸ rfl⟩
private lemma case1_desubst0 {seq : ℕ → Fin 2} {n : ℕ} (hseq : seq n = 0)
    (hext : (cassaigneLangSeq seq n).IsExtendable) {w : Word3}
    (hw : w ∈ cassaigneLangSeq seq n) (hne : w ≠ []) (hhead : w.head? ≠ some 2)
    (hlast : w.getLast? ≠ some 0) :
    ∃ u ∈ cassaigneLangSeq seq (n + 1), w = substWord cassaigneSubst0 u ∧
      extGraphOfLang (cassaigneLangSeq seq n) w =
        case1Step (extGraphOfLang (cassaigneLangSeq seq (n + 1)) u) := by
  obtain ⟨a₀, ha₀⟩ := hext.1 w hw; obtain ⟨b₀, hb₀⟩ := hext.2 ([a₀] ++ w) ha₀
  rw [List.append_assoc] at hb₀
  obtain ⟨v₀, hv₀, p₀, q₀, hpq₀⟩ := mem_cassaigneLangSeq_iff_factor_subst.1 hb₀
  rw [hseq, cassaigneSubst_zero] at hpq₀
  obtain ⟨v₁, u, v₃, rfl, _, hu_eq, _⟩ := infix_split_subst0
    (show (p₀ ++ [a₀]) ++ w ++ ([b₀] ++ q₀) = substWord cassaigneSubst0 v₀ by
      simpa only [List.append_assoc] using hpq₀) hne hhead hlast
  refine ⟨u, (cassaigneLangSeq seq (n + 1)).isFactor_mem ⟨v₁, v₃, rfl⟩ hv₀, hu_eq, ?_⟩
  apply extG; intro a b; rw [case1Step, hasGEdge_ofPredG, Bool.eq_iff_iff, hasGEdge_extGraphOfLang]
  constructor
  · intro hab; rw [mem_cassaigneLangSeq_iff_factor_subst] at hab
    obtain ⟨v, hv, p, q, hpq⟩ := hab; rw [hseq, cassaigneSubst_zero] at hpq
    obtain ⟨u₁, u₂, u₃, rfl, hu1, hu2, hu3⟩ := infix_split_subst0
      (show (p ++ [a]) ++ w ++ ([b] ++ q) = substWord cassaigneSubst0 v by
        simpa only [List.append_assoc] using hpq) hne hhead hlast
    have hu₂_eq : u₂ = u := substWord_cassaigneSubst0_inj (hu2.symm.trans hu_eq); subst hu₂_eq
    obtain ⟨u₁', x, rfl, hx_last⟩ := subst0_tail_extract hu1
    obtain ⟨u₃', rfl⟩ := subst0_head_extract hu3
    have hmem1 : [x] ++ u₂ ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) :=
      (cassaigneLangSeq seq (n + 1)).isFactor_mem ⟨u₁', u₃', by simp [List.append_assoc]⟩ hv
    rw [cassaigneSubst0_last_iff] at hx_last; rcases fin3_cases a with rfl | rfl | rfl
    · simp at hx_last
    · obtain ⟨_, rfl⟩ | ⟨h2, _⟩ := hx_last <;> [exact hasGEdge_extGraphOfLang.2 hmem1; simp at h2]
    · rcases hx_last with ⟨h1, _⟩ | ⟨_, rfl | rfl⟩
      · simp at h1
      · exact Bool.or_eq_true_iff.2 (Or.inl (hasGEdge_extGraphOfLang.2 hmem1))
      · exact Bool.or_eq_true_iff.2 (Or.inr (hasGEdge_extGraphOfLang.2 hmem1))
  · rcases fin3_cases a with rfl | rfl | rfl
    · simp
    · intro h0; rw [hasGEdge_extGraphOfLang] at h0; exact hu_eq ▸ factor_subst0_mem hseq [] rfl h0
    · rw [Bool.or_eq_true, hasGEdge_extGraphOfLang, hasGEdge_extGraphOfLang]; rintro (h1 | h2)
      · exact hu_eq ▸ factor_subst0_mem hseq [0] rfl h1
      · exact hu_eq ▸ factor_subst0_mem hseq [] rfl h2
private lemma case2_desubst0 {seq : ℕ → Fin 2} {n : ℕ} (hseq : seq n = 0)
    (hext : (cassaigneLangSeq seq n).IsExtendable) {w' : Word3}
    (hw : 2 :: w' ∈ cassaigneLangSeq seq n) (hlast : (2 :: w').getLast? ≠ some 0) :
    ∃ v' ∈ cassaigneLangSeq seq (n + 1), w' = substWord cassaigneSubst0 v' ∧
      (2 :: v' ∉ cassaigneLangSeq seq (n + 1) →
        ∀ a b : Fin 3, hasGEdge (extGraphOfLang (cassaigneLangSeq seq n) (2 :: w')) a b = true →
          a = 0) ∧
      (2 :: v' ∈ cassaigneLangSeq seq (n + 1) →
        let Eu := extGraphOfLang (cassaigneLangSeq seq (n + 1)) v'
        let E1 := extGraphOfLang (cassaigneLangSeq seq (n + 1)) (2 :: v')
        extGraphOfLang (cassaigneLangSeq seq n) (2 :: w') =
          case2Step E1 (hasGEdge Eu 1 0) (hasGEdge Eu 1 1) (hasGEdge Eu 1 2)) := by
  have hlast' : w'.getLast? ≠ some 0 := by
    cases w' with | nil => simp | cons d w'' => simpa [List.getLast?_cons_cons] using hlast
  obtain ⟨a₀, ha₀⟩ := hext.1 (2 :: w') hw; obtain ⟨b₀, hb₀⟩ := hext.2 ([a₀] ++ (2 :: w')) ha₀
  rw [List.append_assoc] at hb₀
  obtain ⟨v₀, hv₀, p₀, q₀, hpq₀⟩ := mem_cassaigneLangSeq_iff_factor_subst.1 hb₀
  rw [hseq, cassaigneSubst_zero] at hpq₀
  obtain ⟨v₁, v', v₃, rfl, _, hv'_eq, _⟩ := split_after_two_subst0
    (show (p₀ ++ [a₀]) ++ [2] ++ w' ++ ([b₀] ++ q₀) = substWord cassaigneSubst0 v₀ by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpq₀) hlast'
  have hstep : ∀ a b : Fin 3, [a] ++ (2 :: w') ++ [b] ∈ cassaigneLangSeq seq n →
      (a = 0 ∧ [1] ++ v' ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1)) ∨
      (a = 1 ∧ [0] ++ (2 :: v') ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1)) ∨
      (a = 2 ∧ ([1] ++ (2 :: v') ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) ∨
        [2] ++ (2 :: v') ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1))) := by
    intro a b hab; rw [mem_cassaigneLangSeq_iff_factor_subst] at hab
    obtain ⟨v, hv, p, q, hpq⟩ := hab; rw [hseq, cassaigneSubst_zero] at hpq
    obtain ⟨u₁, u₂, u₃, rfl, hu1, hu2, hu3⟩ := split_after_two_subst0
      (show (p ++ [a]) ++ [2] ++ w' ++ ([b] ++ q) = substWord cassaigneSubst0 v by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpq) hlast'
    have hu₂_eq : u₂ = v' := substWord_cassaigneSubst0_inj (hu2.symm.trans hv'_eq); subst hu₂_eq
    obtain ⟨u₃', rfl⟩ := subst0_head_extract hu3
    obtain ⟨u₁', x, rfl⟩ : ∃ u₁' x, u₁ = u₁' ++ [x] := by
      rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₁', x, rfl⟩
      · simp at hu1
      · exact ⟨u₁', x, List.concat_eq_append⟩
    rw [substWord_append, substWord_singleton] at hu1
    rcases fin3_cases x with rfl | rfl | rfl
    · rw [cassaigneSubst0_zero] at hu1; have hl := congrArg List.getLast? hu1.symm
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_concat] at hl; simp at hl
    · rw [cassaigneSubst0_one] at hu1; have hdrop := congrArg List.reverse hu1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hdrop
      exact Or.inl ⟨hdrop.2.1, (cassaigneLangSeq seq (n + 1)).isFactor_mem
        ⟨u₁', u₃', by simp [List.append_assoc]⟩ hv⟩
    · rw [cassaigneSubst0_two] at hu1
      have hpre : p ++ [a] = substWord cassaigneSubst0 u₁' :=
        List.append_cancel_right (by simpa [List.append_assoc] using hu1)
      obtain ⟨u₁'', x', rfl, hx'_last⟩ := subst0_tail_extract hpre
      rw [cassaigneSubst0_last_iff] at hx'_last
      have hmem1 : [x'] ++ (2 :: u₂) ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) :=
        (cassaigneLangSeq seq (n + 1)).isFactor_mem ⟨u₁'', u₃', by simp [List.append_assoc]⟩ hv
      rcases fin3_cases a with rfl | rfl | rfl
      · simp at hx'_last
      · obtain ⟨_, rfl⟩ | ⟨h2, _⟩ := hx'_last <;> [exact Or.inr (Or.inl ⟨rfl, hmem1⟩); simp at h2]
      · rcases hx'_last with ⟨h1, _⟩ | ⟨_, rfl | rfl⟩
        · simp at h1
        · exact Or.inr (Or.inr ⟨rfl, Or.inl hmem1⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inr hmem1⟩)
  refine ⟨v', (cassaigneLangSeq seq (n + 1)).isFactor_mem ⟨v₁, v₃, rfl⟩ hv₀, hv'_eq, ?_, ?_⟩
  · intro hnot a b hab; rw [hasGEdge_extGraphOfLang] at hab
    rcases hstep a b hab with ⟨rfl, _⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm | hm⟩
    · rfl
    · exact absurd ((cassaigneLangSeq seq (n +
      1)).isFactor_mem ⟨[0], [perm01F3 b], by simp⟩ hm) hnot
    · exact absurd ((cassaigneLangSeq seq (n +
      1)).isFactor_mem ⟨[1], [perm01F3 b], by simp⟩ hm) hnot
    · exact absurd ((cassaigneLangSeq seq (n +
      1)).isFactor_mem ⟨[2], [perm01F3 b], by simp⟩ hm) hnot
  · intro _; apply extG; intro a b
    rw [case2Step, hasGEdge_ofPredG, Bool.eq_iff_iff, hasGEdge_extGraphOfLang]; constructor
    · intro hab; rcases hstep a b hab with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm | hm⟩
      · fin_cases b <;> simpa [perm01F3, hasGEdge_extGraphOfLang] using hm
      all_goals simp [case1Step, hasGEdge_ofPredG, hasGEdge_extGraphOfLang.2 hm]
    · rcases fin3_cases a with rfl | rfl | rfl
      · intro h0; split_ifs at h0 with h00
        · have hm : [1] ++ v' ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) := by
            rw [← hasGEdge_extGraphOfLang]; fin_cases b <;> exact h0
          have hsub : substWord cassaigneSubst0 ([1] ++ v' ++ [perm01F3 b]) ∈
              cassaigneLangSeq seq n := by
            rw [← cassaigneSubst_zero, ← hseq]; exact substWord_cassaigneSubst_mem hm
          obtain ⟨r, hr⟩ :=
            List.head?_eq_some_iff.1 ((cassaigneSubst0_head_iff (perm01F3 b) b).2 rfl)
          rw [substWord_append, substWord_append, substWord_singleton, substWord_singleton,
            cassaigneSubst0_one, ← hv'_eq, hr] at hsub
          exact (cassaigneLangSeq seq n).isFactor_mem ⟨[], r, by simp [List.append_assoc]⟩ hsub
        · exact absurd rfl h00
      · intro hm; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), case1Step,
          hasGEdge_ofPredG, hasGEdge_extGraphOfLang] at hm
        have hm' : [0] ++ (2 :: v') ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) := by
          simpa [List.append_assoc] using hm
        simpa [hv'_eq, substWord_cons, cassaigneSubst0_two, List.append_assoc] using
          factor_subst0_mem hseq [] rfl hm'
      · intro hm; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), case1Step,
          hasGEdge_ofPredG, Bool.or_eq_true, hasGEdge_extGraphOfLang, hasGEdge_extGraphOfLang] at hm
        rcases hm with hm | hm
        · have hm' : [1] ++ (2 :: v') ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) := by
            simpa [List.append_assoc] using hm
          simpa [hv'_eq, substWord_cons, cassaigneSubst0_two, List.append_assoc] using
            factor_subst0_mem hseq [0] rfl hm'
        · have hm' : [2] ++ (2 :: v') ++ [perm01F3 b] ∈ cassaigneLangSeq seq (n + 1) := by
            simpa [List.append_assoc] using hm
          simpa [hv'_eq, substWord_cons, cassaigneSubst0_two, List.append_assoc] using
            factor_subst0_mem hseq [] rfl hm'
private lemma isCassaigneTree_case2_of_parts {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq)
    {n : ℕ} (hseq : seq n = 0) {w' v' : Word3} (hw' : w' = substWord cassaigneSubst0 v')
    (hlast : (2 :: w').getLast? ≠ some 0)
    (hEu : isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq (n + 1)) v') = true)
    (hE1 : 2 :: v' ∈ cassaigneLangSeq seq (n + 1) →
      isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq (n + 1)) (2 :: v')) = true)
    (hw : 2 :: w' ∈ cassaigneLangSeq seq n) :
    isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) (2 :: w')) = true := by
  have hext := cassaigneLangSeq_isExtendable hz ho n
  obtain ⟨v'', _, hv''_eq, hnot, hyes⟩ := case2_desubst0 hseq hext hw hlast
  have hv''_eq' : v'' = v' := substWord_cassaigneSubst0_inj (hv''_eq.symm.trans hw'); subst hv''_eq'
  by_cases h2v : 2 :: v'' ∈ cassaigneLangSeq seq (n + 1)
  · rw [hyes h2v]; set L₁ := cassaigneLangSeq seq (n + 1); set Eu := extGraphOfLang L₁ v''
    set E1 := extGraphOfLang L₁ (2 :: v''); have hext1 :=
      cassaigneLangSeq_isExtendable hz ho (n + 1)
    have hvalid := isValidPair12_of_isCassaigneTree Eu hEu ((hasLeft_extGraphOfLang hext1).2 h2v)
    have hR : ∀ d : Fin 3, hasRight E1 d = hasGEdge Eu 2 d := fun d ↦ by
      rw [Bool.eq_iff_iff, hasRight_extGraphOfLang hext1, mem_rightExtensions_iff,
        hasGEdge_extGraphOfLang]; simp [L₁]
    exact isCassaigneTree_case2Step E1 Eu.e10 Eu.e11 Eu.e12 (hE1 h2v)
      (by rw [hR 0, hR 1, hR 2]; exact hvalid)
  · have hpos := pos_gEdgeCard_of_ext hext hw
    have hl : ∀ a : Fin 3, a ≠ 0 →
        (!hasLeft (extGraphOfLang (cassaigneLangSeq seq n) (2 :: w')) a) = true := fun a ha ↦ by
      rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h; simp only [hasLeft, Bool.or_eq_true] at h
      rcases h with (h | h) | h <;> exact ha (hnot h2v a _ h)
    exact isCassaigneTree_of_left_only_zero _ hpos (hl 1 (by decide)) (hl 2 (by decide))
private lemma isCassaigneTree_extGraph_replicate_two (k : ℕ) (hk : 1 ≤ k)
    (ih : ∀ (seq' : ℕ → Fin 2), HasInfinitelyManyZeros seq' → HasInfinitelyManyOnes seq' →
      ∀ n' (v : Word3), v ∈ cassaigneLangSeq seq' n' → v.length < k →
        isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq' n') v) = true)
    {seq : ℕ → Fin 2} (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq)
    {n : ℕ} (hseq : seq n = 0) (hw : List.replicate k 2 ∈ cassaigneLangSeq seq n) :
    isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) (List.replicate k 2)) = true := by
  obtain ⟨m, hm_le, hm1⟩ := ho n
  have hrun : ∀ (d n : ℕ), seq n = 0 → seq (n + d) = 1 →
      List.replicate k 2 ∈ cassaigneLangSeq seq n →
      isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) (List.replicate k 2)) = true := by
    intro d; induction d with
    | zero => intro n hn0 hn1 _; rw [Nat.add_zero] at hn1; simp [hn0] at hn1
    | succ d ihd =>
      intro n hn0 hn1 hmem; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.replicate_succ] at hmem ⊢
      have hlast2 : ((2 : Fin 3) :: List.replicate k' (2 : Fin 3)).getLast? ≠ some 0 :=
        fun h ↦ by have hm := List.mem_of_getLast? h; simp at hm
      have hv'_mem : List.replicate k' 2 ∈ cassaigneLangSeq seq (n + 1) := by
        obtain ⟨v', hv', hv'_eq, _, _⟩ := case2_desubst0 hn0
          (cassaigneLangSeq_isExtendable hz ho n) hmem hlast2
        have hinj := substWord_cassaigneSubst0_inj
          (hv'_eq.symm.trans (subst0_replicate_two k').symm)
        rwa [hinj] at hv'
      have hEu := ih seq hz ho (n + 1) (List.replicate k' 2) hv'_mem (by simp)
      refine isCassaigneTree_case2_of_parts hz ho hn0 (subst0_replicate_two k').symm
        hlast2 hEu ?_ hmem
      intro h2v; rw [← List.replicate_succ] at h2v ⊢
      rcases fin2_cases (seq (n + 1)) with hnext | hnext
      · exact ihd (n + 1) hnext (by rwa [Nat.add_right_comm]) h2v
      · have hdual : List.replicate (k' + 1) 0 ∈ cassaigneLangSeq (fun r ↦ 1 - seq r) (n + 1) := by
          have := mem_dual_cassaigneLangSeq_iff.2 h2v
          rwa [List.reverse_replicate, List.map_replicate, show perm13 (2 : Fin 3) =
            0 by decide] at this
        cases k' with
        | zero =>
          rw [dualGraph13_extGraphOfLang]; apply isCassaigneTree_dualGraph13
          rw [List.replicate_one, List.reverse_singleton, List.map_singleton,
            show perm13 (2 : Fin 3) = 0 by decide]
          exact extGraphOfLang_zero_end
            (fun N ↦ by obtain ⟨r, hr, hr1⟩ := ho N; exact ⟨r, hr, by simp [hr1]⟩)
            (fun N ↦ by obtain ⟨r, hr, hr0⟩ := hz N; exact ⟨r, hr, by simp [hr0]⟩)
            (by simp [hnext]) (by simpa using hdual) rfl
        | succ k'' =>
          exfalso; rw [mem_cassaigneLangSeq_iff_factor_subst] at hdual
          obtain ⟨v, _, p, q, hpq⟩ := hdual
          rw [show (1 : Fin 2) - seq (n + 1) = 0 by simp [hnext], cassaigneSubst_zero] at hpq
          have hhead := zero_followed_by_two_subst0
            (show p ++ [0] ++ (0 :: List.replicate k'' 0 ++ q) = substWord cassaigneSubst0 v by
              simpa [List.replicate_succ, List.append_assoc] using hpq)
          simp at hhead
  exact hrun (m - n) n hseq (by rwa [Nat.add_sub_cancel' hm_le]) hw
private lemma isCassaigneTree_of_zero_mem (L_len : ℕ)
    (ih : ∀ (seq' : ℕ → Fin 2), HasInfinitelyManyZeros seq' → HasInfinitelyManyOnes seq' →
      ∀ n' (v : Word3), v ∈ cassaigneLangSeq seq' n' → v.length < L_len →
        isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq' n') v) = true)
    {seq : ℕ → Fin 2} (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq)
    {n : ℕ} (hseq : seq n = 0) {u : Word3} (hu : u ∈ cassaigneLangSeq seq n)
    (hlen : u.length = L_len) (h0 : (0 : Fin 3) ∈ u) :
    isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) u) = true := by
  by_cases hlast : u.getLast? = some 0
  · exact extGraphOfLang_zero_end hz ho hseq hu hlast
  · have hne : u ≠ [] := fun h ↦ by simp [h] at h0
    by_cases hhead2 : u.head? = some 2
    · obtain ⟨u', rfl⟩ : ∃ u', u = 2 :: u' := by
        cases u with | nil => simp at hne | cons d u' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead2; exact ⟨u', hhead2 ▸ rfl⟩
      obtain ⟨v', hv'_mem, hv'_eq, _, _⟩ := case2_desubst0 hseq
        (cassaigneLangSeq_isExtendable hz ho n) hu hlast
      have h0u' : (0 : Fin 3) ∈ u' := by
        rcases List.mem_cons.1 h0 with h | h
        · exact absurd h (by decide)
        · exact h
      have h1v' : (1 : Fin 3) ∈ v' :=
        by_contra fun h1 ↦ not_mem_zero_subst0_of_not_mem_one h1 (hv'_eq ▸ h0u')
      have hlt : v'.length < u'.length := hv'_eq ▸ length_subst0_strict_of_one_mem h1v'
      simp only [List.length_cons] at hlen
      exact isCassaigneTree_case2_of_parts hz ho hseq hv'_eq hlast
        (ih seq hz ho (n + 1) v' hv'_mem (by omega))
        (fun h2v ↦ ih seq hz ho (n + 1) (2 :: v') h2v (by simp only [List.length_cons]; omega)) hu
    · obtain ⟨v, hv_mem, hv_eq, hstep⟩ := case1_desubst0 hseq
        (cassaigneLangSeq_isExtendable hz ho n) hu hne hhead2 hlast
      have h1v : (1 : Fin 3) ∈ v :=
        by_contra fun h1 ↦ not_mem_zero_subst0_of_not_mem_one h1 (hv_eq ▸ h0)
      have hlt : v.length < L_len := by
        rw [← hlen, hv_eq]; exact length_subst0_strict_of_one_mem h1v
      rw [hstep]; exact isCassaigneTree_case1Step _ (ih seq hz ho (n + 1) v hv_mem hlt)
private lemma isCassaigneTree_extGraphOfLang (L_len : ℕ) :
    ∀ (seq : ℕ → Fin 2), HasInfinitelyManyZeros seq → HasInfinitelyManyOnes seq →
      ∀ n (w : Word3), w ∈ cassaigneLangSeq seq n → w.length = L_len →
        isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq n) w) = true := by
  induction L_len using Nat.strong_induction_on with
  | ind L_len ih =>
    intro seq hz ho n w hw hlen; cases L_len with
    | zero => obtain rfl : w = [] := List.length_eq_zero_iff.1 hlen
              exact isCassaigneTree_extGraph_nil hz ho n
    | succ k =>
      have hih : ∀ (seq' : ℕ → Fin 2), HasInfinitelyManyZeros seq' → HasInfinitelyManyOnes seq' →
          ∀ n' (v : Word3), v ∈ cassaigneLangSeq seq' n' → v.length < k + 1 →
            isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq' n') v) = true :=
        fun s hs1 hs2 m v hv hl ↦ ih v.length hl s hs1 hs2 m v hv rfl
      have h_len_eq : ∀ (seq' : ℕ → Fin 2), HasInfinitelyManyZeros seq' →
          HasInfinitelyManyOnes seq' → ∀ m (v : Word3), v ∈ cassaigneLangSeq seq' m →
          v.length = k + 1 → v.length = (substWord cassaigneSubst0 v).length →
          isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq' m) v) = true := by
        intro seq' hz' ho' m v hv hvlen hvsub
        have hz'' : HasInfinitelyManyZeros (fun r ↦ 1 - seq' r) := fun N ↦ by
          obtain ⟨r, hr, hr1⟩ := ho' N; exact ⟨r, hr, by simp [hr1]⟩
        have ho'' : HasInfinitelyManyOnes (fun r ↦ 1 - seq' r) := fun N ↦ by
          obtain ⟨r, hr, hr0⟩ := hz' N; exact ⟨r, hr, by simp [hr0]⟩
        rcases fin2_cases (seq' m) with hm0 | hm1
        · by_cases hrep : v = List.replicate (k + 1) 2
          · rw [hrep] at hv ⊢
            exact isCassaigneTree_extGraph_replicate_two (k + 1) (by omega) hih hz' ho' hm0 hv
          · exact isCassaigneTree_of_zero_mem (k + 1) hih hz' ho' hm0 hv hvlen
              (mem_zero_of_length_eq_subst0 hvsub (by rwa [hvlen]))
        · rw [dualGraph13_extGraphOfLang]; apply isCassaigneTree_dualGraph13
          have hdual := mem_dual_cassaigneLangSeq_iff.2 hv
          by_cases hrep0 : v = List.replicate (k + 1) 0
          · have hrep2 : v.reverse.map ⇑perm13 = List.replicate (k + 1) 2 := by
              rw [hrep0, List.reverse_replicate, List.map_replicate]; rfl
            rw [hrep2] at hdual ⊢
            exact isCassaigneTree_extGraph_replicate_two (k + 1) (by omega) hih hz'' ho''
              (by simp [hm1]) hdual
          · have h2v : (2 : Fin 3) ∈ v := by
              by_contra h2
              have h1v : (1 : Fin 3) ∉ v :=
                fun h1 ↦ Nat.ne_of_lt (length_subst0_strict_of_one_mem h1) hvsub
              apply hrep0; apply List.ext_getElem (by simp [hvlen])
              intro i hi1 _; rw [List.getElem_replicate]
              rcases fin3_cases v[i] with h | h | h
              · exact h
              · exact absurd (h ▸ List.getElem_mem hi1) h1v
              · exact absurd (h ▸ List.getElem_mem hi1) h2
            exact isCassaigneTree_of_zero_mem (k + 1) hih hz'' ho'' (by simp [hm1]) hdual
              (by simp [hvlen]) (List.mem_map.2 ⟨2, List.mem_reverse.2 h2v, by decide⟩)
      have h_zero_case : ∀ (seq' : ℕ → Fin 2), HasInfinitelyManyZeros seq' →
          HasInfinitelyManyOnes seq' → ∀ n', seq' n' = 0 →
          ∀ w' : Word3, w' ∈ cassaigneLangSeq seq' n' → w'.length = k + 1 →
            isCassaigneTree (extGraphOfLang (cassaigneLangSeq seq' n') w') = true := by
        intro seq' hz' ho' n' hseq' w' hw' hlen'
        by_cases hlast : w'.getLast? = some 0
        · exact extGraphOfLang_zero_end hz' ho' hseq' hw' hlast
        · have hne : w' ≠ [] := fun h ↦ by simp [h] at hlen'
          by_cases hhead2 : w'.head? = some 2
          · obtain ⟨w'', rfl⟩ : ∃ w'', w' = 2 :: w'' := by
              cases w' with | nil => simp at hlen' | cons d w'' =>
                simp only [List.head?_cons, Option.some.injEq] at hhead2; exact ⟨w'', hhead2 ▸ rfl⟩
            obtain ⟨v', hv'_mem, hv'_eq, _, _⟩ := case2_desubst0 hseq'
              (cassaigneLangSeq_isExtendable hz' ho' n') hw' hlast
            have hv'_le : v'.length ≤ w''.length := hv'_eq ▸ length_le_subst0 v'
            have hEu := hih seq' hz' ho' (n' + 1) v' hv'_mem
              (by simp only [List.length_cons] at hlen'; omega)
            refine isCassaigneTree_case2_of_parts hz' ho' hseq' hv'_eq hlast hEu ?_ hw'
            intro h2v; by_cases hlt : (2 :: v').length < k + 1
            · exact hih seq' hz' ho' (n' + 1) (2 :: v') h2v hlt
            · have heq_len : (2 :: v').length = k + 1 := by
                simp only [List.length_cons] at hlen' hlt ⊢; omega
              have hsub_len : (2 :: v').length = (substWord cassaigneSubst0 (2 :: v')).length := by
                rw [List.length_cons, substWord_cons, cassaigneSubst0_two, List.length_append,
                  List.length_singleton, ← hv'_eq]; simp only [List.length_cons] at hlen' heq_len
                omega
              exact h_len_eq seq' hz' ho' (n' + 1) (2 :: v') h2v heq_len hsub_len
          · obtain ⟨u, hu_mem, hu_eq, hstep⟩ := case1_desubst0 hseq'
              (cassaigneLangSeq_isExtendable hz' ho' n') hw' hne hhead2 hlast
            rw [hstep]; apply isCassaigneTree_case1Step; by_cases hlt : u.length < k + 1
            · exact hih seq' hz' ho' (n' + 1) u hu_mem hlt
            · have hu_le : u.length ≤ w'.length := hu_eq ▸ length_le_subst0 u
              have heq_len : u.length = k + 1 := by omega
              exact h_len_eq seq' hz' ho' (n' + 1) u hu_mem heq_len
                (by rw [← hu_eq, hlen', heq_len])
      rcases fin2_cases (seq n) with h0 | h1
      · exact h_zero_case seq hz ho n h0 w hw hlen
      · rw [dualGraph13_extGraphOfLang]; apply isCassaigneTree_dualGraph13
        exact h_zero_case (fun m ↦ 1 - seq m)
          (fun N ↦ by obtain ⟨r, hr, hr1⟩ := ho N; exact ⟨r, hr, by simp [hr1]⟩)
          (fun N ↦ by obtain ⟨r, hr, hr0⟩ := hz N; exact ⟨r, hr, by simp [hr0]⟩)
          n (by simp [h1]) (w.reverse.map ⇑perm13) (mem_dual_cassaigneLangSeq_iff.2 hw)
          (by simp [hlen])

/-- Every word in `cassaigneLangSeq seq n` has multiplicity `0` when `seq` contains infinitely
many `0`s and infinitely many `1`s. -/
theorem multiplicity_cassaigneLangSeq_eq_zero {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n : ℕ)
    {w : Word3} (hw : w ∈ cassaigneLangSeq seq n) :
    multiplicity (cassaigneLangSeq seq n) w = 0 :=
  multiplicity_eq_zero_of_isCassaigneTree (cassaigneLangSeq_isExtendable hz ho n)
    (isCassaigneTree_extGraphOfLang w.length seq hz ho n w hw rfl)

/-- Exact factor complexity `p(k) = 2 * k + 1` for the shifted Cassaigne language
`cassaigneLangSeq seq n` whenever `seq` has infinitely many `0`s and infinitely many `1`s. -/
theorem factorComplexity_cassaigneLangSeq {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (n k : ℕ) :
    factorComplexity (cassaigneLangSeq seq n) k = 2 * k + 1 := by
  induction k with
  | zero => rw [factorComplexity_zero_of_nil_mem (nil_mem_cassaigneLangSeq seq n)]
  | succ k ih =>
    have hdiff := factorComplexity_succ_sub_eq_bispecial_of_extendable
      (nil_mem_cassaigneLangSeq seq n) (cassaigneLangSeq_isExtendable hz ho n) k
    have hsum : ∑ w ∈ bispecialFinsetBelow (cassaigneLangSeq seq n) k,
        multiplicity (cassaigneLangSeq seq n) w = 0 :=
      Finset.sum_eq_zero fun w hw ↦
        multiplicity_cassaigneLangSeq_eq_zero hz ho n (mem_bispecialFinsetBelow_iff.1 hw).1
    rw [hsum, add_zero, factorComplexity_cassaigneLangSeq_one] at hdiff; omega

/-- Exact factor complexity `p(k) = 2 * k + 1` for the base Cassaigne language
`cassaigneLang seq` whenever `seq` has infinitely many `0`s and infinitely many `1`s. -/
theorem factorComplexity_cassaigneLang {seq : ℕ → Fin 2}
    (hz : HasInfinitelyManyZeros seq) (ho : HasInfinitelyManyOnes seq) (k : ℕ) :
    factorComplexity (cassaigneLang seq) k = 2 * k + 1 := by
  rw [cassaigneLang_def]; exact factorComplexity_cassaigneLangSeq hz ho 0 k

end TreePreservation

end Papers.arxiv_2410_02032
