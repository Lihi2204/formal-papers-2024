module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Local Enumeration and Majority Lower Bounds

This module formalizes Section 1 (`sections/introduction.tex`) and Section 2
(`sections/preliminaries.tex`) of `arXiv:2403.09134` on top of the canonical `CslibFrontier`
carriers `Cslib.Logic.PL.CNF`, `Cslib.Circuits.Boolean.AltFormula`, `Cslib.BitString.weight`,
and `Cslib.majority`.

## Main definitions

* `Papers.arxiv_2403_09134.IsKCNF`, `IsUniformKCNF`, `IsMonotoneCNF`: width-bounded,
  exact-width, and monotone CNF formulas.
* `Papers.arxiv_2403_09134.IsTransversal`, `IsMinimalTransversal`, `transversalNumber`,
  `minTransversals`, `numMinTransversals`: transversals, minimal transversals, transversal number
  `τ(F)`, and minimum-size transversal collection `Γ(F)` (`sections/preliminaries.tex`).
* `Papers.arxiv_2403_09134.flipCNF`: literal-flipping reduction from `Enum(k, t)` around an
  arbitrary initial assignment `α` to `Enumz(k)` around `0^n`.
* `Papers.arxiv_2403_09134.IsSigma3k`, `ComputesSigma3`: depth-3 `Σ^k_3` circuits as
  `Cslib.Circuits.Boolean.AltFormula n 3` with bottom fan-in at most `k`.
* `Papers.arxiv_2403_09134.majBlockCNF`: the block-majority `k`-CNF lower-bound family `Maj_{n,k}`
  (`sections/introduction.tex`).

## Main results

* `Papers.arxiv_2403_09134.sigma3k_majority_lower_bound_of_enum_bound`: Proposition 1 (1)
  (`sections/introduction.tex`), reducing `Σ^k_3` circuit lower bounds for `Cslib.majority` to
  upper bounds on `Enum(k, ⌈n/2⌉)`.
* `Papers.arxiv_2403_09134.ksat_decision_of_enum`: Proposition 1 (2)
  (`sections/introduction.tex`), reducing `k`-SAT to `Enum(k, t)` over `0 ≤ t ≤ ⌊n/2⌋` from `0^n`
  and `1^n`.
* `Papers.arxiv_2403_09134.exists_uniform_kCNF`: Proposition `prop:monotone-k-cnf-uniform`
  (`sections/preliminaries.tex`), padding every `k`-CNF with `τ(F) + k ≤ n` to a uniform-width
  `k`-CNF with the same transversal number and containing all transversals of `F`.
* `Papers.arxiv_2403_09134.numMinTransversals_majBlockCNF`: exact count
  `((2 * (k - 1)).choose (k - 1)) ^ m` of minimum-size transversals of `Maj_{n,k}`.
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

section CNFBasics

variable {V : Type*}

/-- A clause has distinct underlying variables (no repeated or complementary variable). -/
@[expose] def ClauseDistinctVars (c : Clause V) : Prop :=
  (c.map Prod.fst).Nodup

theorem clauseDistinctVars_iff (c : Clause V) :
    ClauseDistinctVars c ↔ (c.map Prod.fst).Nodup := Iff.rfl

/-- A CNF formula is a `k`-CNF when every clause has at most `k` literals. -/
@[expose] def IsKCNF (k : ℕ) (F : CNF V) : Prop :=
  ∀ c ∈ F, c.length ≤ k

/-- A CNF formula is a clean `k`-CNF when every clause has distinct variables and width `≤ k`. -/
@[expose] def IsCleanKCNF (k : ℕ) (F : CNF V) : Prop :=
  ∀ c ∈ F, c.length ≤ k ∧ ClauseDistinctVars c

/-- A CNF formula is a uniform `k`-CNF when every clause has exact width `k` and distinct
variables. -/
@[expose] def IsUniformKCNF (k : ℕ) (F : CNF V) : Prop :=
  ∀ c ∈ F, c.length = k ∧ ClauseDistinctVars c

/-- A clause is monotone (positive) when every literal in it is positive. -/
@[expose] def IsMonotoneClause (c : Clause V) : Prop :=
  ∀ l ∈ c, l.2 = true

/-- A CNF formula is monotone when every clause in it is monotone. -/
@[expose] def IsMonotoneCNF (F : CNF V) : Prop :=
  ∀ c ∈ F, IsMonotoneClause c

/-- Indicator Boolean assignment setting variables in `S` to `true` and others to `false`. -/
@[expose] def assignmentOfFinset [DecidableEq V] (S : Finset V) : V → Bool :=
  fun v ↦ decide (v ∈ S)

/-- The set of variables assigned `true` by a Boolean assignment `α`. -/
def finsetOfAssignment [Fintype V] (α : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ α v = true

theorem assignmentOfFinset_apply [DecidableEq V] (S : Finset V) (v : V) :
    assignmentOfFinset S v = decide (v ∈ S) := by rfl

@[simp]
theorem mem_finsetOfAssignment [Fintype V] (α : V → Bool) (v : V) :
    v ∈ finsetOfAssignment α ↔ α v = true := by
  simp [finsetOfAssignment]

@[simp]
theorem finsetOfAssignment_assignmentOfFinset [Fintype V] [DecidableEq V] (S : Finset V) :
    finsetOfAssignment (assignmentOfFinset S) = S := by
  ext v
  simp [finsetOfAssignment, assignmentOfFinset]

@[simp]
theorem assignmentOfFinset_finsetOfAssignment [Fintype V] [DecidableEq V] (α : V → Bool) :
    assignmentOfFinset (finsetOfAssignment α) = α := by
  funext v
  cases h : α v <;> simp [assignmentOfFinset, finsetOfAssignment, h]

theorem card_finsetOfAssignment_eq_weight [Fintype V] (α : V → Bool) :
    (finsetOfAssignment α).card = weight α := by rfl

theorem weight_assignmentOfFinset [Fintype V] [DecidableEq V] (S : Finset V) :
    weight (assignmentOfFinset S) = S.card := by
  rw [← card_finsetOfAssignment_eq_weight, finsetOfAssignment_assignmentOfFinset]

/-- A subset `S` of variables is a transversal of `F` if setting `S` to `1` and `X \ S` to `0`
satisfies `F` (`sections/preliminaries.tex`, Definition 1). -/
@[expose] def IsTransversal [DecidableEq V] (F : CNF V) (S : Finset V) : Prop :=
  F.eval (assignmentOfFinset S) = true

instance instDecidableIsTransversal [DecidableEq V] (F : CNF V) (S : Finset V) :
    Decidable (IsTransversal F S) :=
  inferInstanceAs (Decidable (F.eval (assignmentOfFinset S) = true))

/-- A transversal `S` is minimal if no proper subset of `S` is a transversal. -/
@[expose] def IsMinimalTransversal [DecidableEq V] (F : CNF V) (S : Finset V) : Prop :=
  IsTransversal F S ∧ ∀ T ∈ S.powerset, T ≠ S → ¬ IsTransversal F T

instance instDecidableIsMinimalTransversal [DecidableEq V] (F : CNF V) (S : Finset V) :
    Decidable (IsMinimalTransversal F S) :=
  inferInstanceAs
    (Decidable (IsTransversal F S ∧ ∀ T ∈ S.powerset, T ≠ S → ¬ IsTransversal F T))

theorem isMinimalTransversal_iff [DecidableEq V] (F : CNF V) (S : Finset V) :
    IsMinimalTransversal F S ↔ IsTransversal F S ∧ ∀ T, T ⊂ S → ¬ IsTransversal F T := by
  simp only [IsMinimalTransversal, Finset.mem_powerset]
  constructor
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun T hT ↦ hmin T hT.subset hT.ne⟩
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun T hsub hne ↦ hmin T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)⟩

theorem isTransversal_iff_eval [DecidableEq V] (F : CNF V) (S : Finset V) :
    IsTransversal F S ↔ F.eval (assignmentOfFinset S) = true := Iff.rfl

theorem isTransversal_finsetOfAssignment_iff [Fintype V] [DecidableEq V] (F : CNF V)
    (α : V → Bool) :
    IsTransversal F (finsetOfAssignment α) ↔ F.eval α = true := by
  rw [IsTransversal, assignmentOfFinset_finsetOfAssignment]

theorem isTransversal_iff_forall_clause [DecidableEq V] (F : CNF V) (S : Finset V) :
    IsTransversal F S ↔
      ∀ c ∈ F, ∃ l ∈ c, (l.2 = true ∧ l.1 ∈ S) ∨ (l.2 = false ∧ l.1 ∉ S) := by
  rw [IsTransversal, CNF.eval_eq_true_iff]
  refine forall₂_congr fun c _ ↦ ?_
  rw [Clause.eval_eq_true_iff]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
  cases hb : l.2 <;> simp [assignmentOfFinset]

theorem isTransversal_monotone_iff [DecidableEq V] {F : CNF V} (hM : IsMonotoneCNF F)
    (S : Finset V) :
    IsTransversal F S ↔ ∀ c ∈ F, ∃ v, (v, true) ∈ c ∧ v ∈ S := by
  rw [isTransversal_iff_forall_clause]
  refine forall₂_congr fun c hc ↦ ?_
  constructor
  · rintro ⟨⟨v, b⟩, hmem, ⟨_, hv⟩ | ⟨hb, _⟩⟩
    · have hbt : b = true := hM c hc (v, b) hmem
      subst hbt
      exact ⟨v, hmem, hv⟩
    · have hbt : b = true := hM c hc (v, b) hmem
      simp only at hb
      rw [hb] at hbt
      exact Bool.noConfusion hbt
  · rintro ⟨v, hmem, hv⟩
    exact ⟨(v, true), hmem, Or.inl ⟨rfl, hv⟩⟩

theorem isTransversal_superset_of_monotone [DecidableEq V] {F : CNF V} (hM : IsMonotoneCNF F)
    {S T : Finset V} (hST : S ⊆ T) (hS : IsTransversal F S) :
    IsTransversal F T := by
  rw [isTransversal_monotone_iff hM] at hS ⊢
  intro c hc
  obtain ⟨v, hmem, hv⟩ := hS c hc
  exact ⟨v, hmem, hST hv⟩

/-- The finite set of all transversals of `F` over a finite variable type `V`. -/
def allTransversals [Fintype V] [DecidableEq V] (F : CNF V) : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ F.eval (assignmentOfFinset S) = true

@[simp]
theorem mem_allTransversals [Fintype V] [DecidableEq V] {F : CNF V} {S : Finset V} :
    S ∈ allTransversals F ↔ IsTransversal F S := by
  simp [allTransversals, IsTransversal]

theorem satisfiable_iff_allTransversals_nonempty [Fintype V] [DecidableEq V] (F : CNF V) :
    F.Satisfiable ↔ (allTransversals F).Nonempty := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨finsetOfAssignment α, mem_allTransversals.mpr
      ((isTransversal_finsetOfAssignment_iff F α).mpr hα)⟩
  · rintro ⟨S, hS⟩
    exact ⟨assignmentOfFinset S, mem_allTransversals.mp hS⟩

/-- The transversal number `τ(F)` of a CNF formula `F`: minimum cardinality of a transversal of `F`
(returning `0` when `F` is unsatisfiable; all theorems guard satisfiability). -/
def transversalNumber [Fintype V] [DecidableEq V] (F : CNF V) : ℕ :=
  if h : (allTransversals F).Nonempty then
    ((allTransversals F).image Finset.card).min' (h.image Finset.card)
  else 0

/-- The collection `Γ(F)` of all minimum-size transversals of `F`. -/
def minTransversals [Fintype V] [DecidableEq V] (F : CNF V) : Finset (Finset V) :=
  (allTransversals F).filter fun S ↦ S.card = transversalNumber F

/-- The number `#Γ(F)` of minimum-size transversals of `F`. -/
@[expose] def numMinTransversals [Fintype V] [DecidableEq V] (F : CNF V) : ℕ :=
  (minTransversals F).card

theorem numMinTransversals_eq_card [Fintype V] [DecidableEq V] (F : CNF V) :
    numMinTransversals F = (minTransversals F).card := rfl

theorem transversalNumber_le_card [Fintype V] [DecidableEq V] {F : CNF V} {S : Finset V}
    (hS : IsTransversal F S) : transversalNumber F ≤ S.card := by
  have hne : (allTransversals F).Nonempty := ⟨S, mem_allTransversals.mpr hS⟩
  simp only [transversalNumber, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S, mem_allTransversals.mpr hS, rfl⟩)

theorem exists_transversal_card_eq_transversalNumber [Fintype V] [DecidableEq V] {F : CNF V}
    (hSat : F.Satisfiable) :
    ∃ S : Finset V, IsTransversal F S ∧ S.card = transversalNumber F := by
  have hne : (allTransversals F).Nonempty :=
    (satisfiable_iff_allTransversals_nonempty F).mp hSat
  have hmem := Finset.min'_mem ((allTransversals F).image Finset.card) (hne.image Finset.card)
  rw [Finset.mem_image] at hmem
  obtain ⟨S, hS, hcard⟩ := hmem
  refine ⟨S, mem_allTransversals.mp hS, ?_⟩
  simp only [transversalNumber, hne, ↓reduceDIte, hcard]

theorem transversalNumber_eq_of_bounds [Fintype V] [DecidableEq V] {F : CNF V} {t : ℕ}
    (h_lb : ∀ S, IsTransversal F S → t ≤ S.card)
    (h_ex : ∃ S, IsTransversal F S ∧ S.card = t) :
    transversalNumber F = t := by
  obtain ⟨S, hS, hcard⟩ := h_ex
  have hle : transversalNumber F ≤ t := hcard ▸ transversalNumber_le_card hS
  have hSat : F.Satisfiable := ⟨assignmentOfFinset S, hS⟩
  obtain ⟨T, hT, hTcard⟩ := exists_transversal_card_eq_transversalNumber hSat
  have hge : t ≤ transversalNumber F := hTcard ▸ h_lb T hT
  omega

theorem mem_minTransversals [Fintype V] [DecidableEq V] {F : CNF V} {S : Finset V} :
    S ∈ minTransversals F ↔ IsTransversal F S ∧ S.card = transversalNumber F := by
  simp [minTransversals]

theorem isMinimalTransversal_of_mem_minTransversals [Fintype V] [DecidableEq V] {F : CNF V}
    {S : Finset V} (hS : S ∈ minTransversals F) : IsMinimalTransversal F S := by
  rw [mem_minTransversals] at hS
  rw [isMinimalTransversal_iff]
  refine ⟨hS.1, fun T hTS hT ↦ ?_⟩
  have hlt : T.card < S.card := Finset.card_lt_card hTS
  have hle : transversalNumber F ≤ T.card := transversalNumber_le_card hT
  omega

theorem minTransversals_nonempty [Fintype V] [DecidableEq V] {F : CNF V} (hSat : F.Satisfiable) :
    (minTransversals F).Nonempty := by
  obtain ⟨S, hS, hcard⟩ := exists_transversal_card_eq_transversalNumber hSat
  exact ⟨S, mem_minTransversals.mpr ⟨hS, hcard⟩⟩

theorem transversalNumber_le_card_type [Fintype V] [DecidableEq V] {F : CNF V}
    (hSat : F.Satisfiable) : transversalNumber F ≤ Fintype.card V := by
  obtain ⟨S, _, hcard⟩ := exists_transversal_card_eq_transversalNumber hSat
  rw [← hcard]
  exact Finset.card_le_univ S

end CNFBasics

section FlipReduction

variable {V : Type*}

/-- Flip the polarity of literal `l` on coordinates where `α` is `true`
(`sections/preliminaries.tex:69-82`). -/
@[expose] def flipLiteral (α : V → Bool) (l : Literal V) : Literal V :=
  (l.1, xor l.2 (α l.1))

/-- Flip literals of a clause according to an initial assignment `α`. -/
@[expose] def flipClause (α : V → Bool) (c : Clause V) : Clause V :=
  c.map (flipLiteral α)

/-- Flip literals of a CNF formula according to an initial assignment `α`. -/
@[expose] def flipCNF (α : V → Bool) (F : CNF V) : CNF V :=
  F.map (flipClause α)

theorem mem_flipCNF {α : V → Bool} {F : CNF V} {c' : Clause V} :
    c' ∈ flipCNF α F ↔ ∃ c ∈ F, flipClause α c = c' :=
  List.mem_map

theorem length_filter_pos_flipClause_true (c : Clause V) :
    ((flipClause (fun _ ↦ true) c).filter fun l ↦ l.2).length =
      (c.filter fun l ↦ !l.2).length := by
  unfold flipClause
  rw [List.filter_map, List.length_map]
  congr 1

@[simp]
theorem length_flipClause (α : V → Bool) (c : Clause V) :
    (flipClause α c).length = c.length :=
  List.length_map _

theorem map_fst_flipClause (α : V → Bool) (c : Clause V) :
    (flipClause α c).map Prod.fst = c.map Prod.fst := by
  simp [flipClause, flipLiteral, List.map_map, Function.comp_def]

theorem isKCNF_flipCNF {k : ℕ} (α : V → Bool) {F : CNF V} (hF : IsKCNF k F) :
    IsKCNF k (flipCNF α F) := by
  intro c hc
  rw [flipCNF, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [length_flipClause]
  exact hF c' hc'

theorem isCleanKCNF_flipCNF {k : ℕ} (α : V → Bool) {F : CNF V} (hF : IsCleanKCNF k F) :
    IsCleanKCNF k (flipCNF α F) := by
  intro c hc
  rw [flipCNF, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨by rw [length_flipClause]; exact (hF c' hc').1,
    by rw [ClauseDistinctVars, map_fst_flipClause]; exact (hF c' hc').2⟩

/-- Pointwise XOR of two Boolean assignments `y ⊕ α`. -/
@[expose] def xorAssign (y α : V → Bool) : V → Bool :=
  fun v ↦ xor (y v) (α v)

theorem xorAssign_not_true (α : V → Bool) :
    xorAssign (fun v ↦ !α v) (fun _ ↦ true) = α := by
  funext v
  unfold xorAssign
  dsimp only
  cases α v <;> rfl

theorem eval_flipLiteral (α y : V → Bool) (l : Literal V) :
    Literal.eval y (flipLiteral α l) = Literal.eval (xorAssign y α) l := by
  obtain ⟨v, b⟩ := l
  simp only [flipLiteral, xorAssign, Literal.eval]
  cases y v <;> cases α v <;> cases b <;> rfl

theorem eval_flipClause (α y : V → Bool) (c : Clause V) :
    (flipClause α c).eval y = c.eval (xorAssign y α) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [flipClause, List.map_cons, Clause.eval_cons, Clause.eval_cons, eval_flipLiteral,
      ← flipClause, ih]

/-- For every assignment `y`, `(flipCNF α F).eval y = F.eval (y ⊕ α)`
(`sections/preliminaries.tex:79`). -/
theorem eval_flipCNF (α y : V → Bool) (F : CNF V) :
    (flipCNF α F).eval y = F.eval (xorAssign y α) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [flipCNF, List.map_cons, CNF.eval_cons, CNF.eval_cons, eval_flipClause, ← flipCNF, ih]

theorem hammingDist_xorAssign_right [Fintype V] (y α : V → Bool) :
    hammingDist (xorAssign y α) α = weight y := by
  unfold hammingDist weight xorAssign
  congr 1
  ext v
  cases hy : y v <;> cases hα : α v <;> simp [hy, hα]

theorem xorAssign_xorAssign (y α : V → Bool) :
    xorAssign (xorAssign y α) α = y := by
  funext v
  simp only [xorAssign]
  cases y v <;> cases α v <;> rfl

/-- The set of satisfying assignments of `F` at exact Hamming distance `t` from `α`. -/
@[expose] def enumSolutions [Fintype V] [DecidableEq V] (F : CNF V) (α : V → Bool) (t : ℕ) :
    Finset (V → Bool) :=
  Finset.univ.filter fun β ↦ F.eval β = true ∧ hammingDist β α = t

theorem mem_enumSolutions [Fintype V] [DecidableEq V] {F : CNF V} {α : V → Bool} {t : ℕ}
    {β : V → Bool} :
    β ∈ enumSolutions F α t ↔ F.eval β = true ∧ hammingDist β α = t := by
  simp [enumSolutions]

/-- Cardinality-preserving bijection between satisfying assignments of `F` at Hamming distance `t`
from `α` and transversals of `flipCNF α F` of size `t`. -/
theorem card_enumSolutions_eq_card_transversals [Fintype V] [DecidableEq V]
    (F : CNF V) (α : V → Bool) (t : ℕ) :
    (enumSolutions F α t).card =
      ((allTransversals (flipCNF α F)).filter fun S ↦ S.card = t).card := by
  refine Finset.card_nbij' (fun β ↦ finsetOfAssignment (xorAssign β α))
    (fun S ↦ xorAssign (assignmentOfFinset S) α) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [Finset.mem_coe, enumSolutions, Finset.mem_filter] at hβ
    rw [Finset.mem_coe]
    refine Finset.mem_filter.mpr ⟨mem_allTransversals.mpr ?_, ?_⟩
    · rw [isTransversal_finsetOfAssignment_iff, eval_flipCNF, xorAssign_xorAssign]
      exact hβ.2.1
    · rw [card_finsetOfAssignment_eq_weight]
      have hhd := hammingDist_xorAssign_right (xorAssign β α) α
      rw [xorAssign_xorAssign] at hhd
      omega
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter, mem_allTransversals, IsTransversal] at hS
    rw [Finset.mem_coe, enumSolutions]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← eval_flipCNF]; exact hS.1
    · rw [hammingDist_xorAssign_right, weight_assignmentOfFinset]; exact hS.2
  · intro β _
    dsimp only
    rw [assignmentOfFinset_finsetOfAssignment, xorAssign_xorAssign]
  · intro S _
    dsimp only
    rw [xorAssign_xorAssign, finsetOfAssignment_assignmentOfFinset]

/-- Under the `Enum(k, t)` promise (no satisfying assignment at Hamming distance `< t` from `α`,
and at least one at distance `t`), `transversalNumber (flipCNF α F) = t` and
`#(enumSolutions F α t) = numMinTransversals (flipCNF α F)`. -/
theorem card_enumSolutions_eq_numMinTransversals [Fintype V] [DecidableEq V]
    {F : CNF V} {α : V → Bool} {t : ℕ}
    (h_none_lt : ∀ β : V → Bool, F.eval β = true → t ≤ hammingDist β α)
    (h_ex : (enumSolutions F α t).Nonempty) :
    transversalNumber (flipCNF α F) = t ∧
      (enumSolutions F α t).card = numMinTransversals (flipCNF α F) := by
  have hτ : transversalNumber (flipCNF α F) = t := by
    refine transversalNumber_eq_of_bounds (fun S hS ↦ ?_) ?_
    · rw [IsTransversal, eval_flipCNF] at hS
      have hge := h_none_lt (xorAssign (assignmentOfFinset S) α) hS
      rwa [hammingDist_xorAssign_right, weight_assignmentOfFinset] at hge
    · obtain ⟨β, hβ⟩ := h_ex
      simp only [enumSolutions, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      refine ⟨finsetOfAssignment (xorAssign β α), ?_, ?_⟩
      · rw [isTransversal_finsetOfAssignment_iff, eval_flipCNF, xorAssign_xorAssign]
        exact hβ.1
      · rw [card_finsetOfAssignment_eq_weight]
        have hhd := hammingDist_xorAssign_right (xorAssign β α) α
        rw [xorAssign_xorAssign] at hhd
        omega
  refine ⟨hτ, ?_⟩
  rw [card_enumSolutions_eq_card_transversals, numMinTransversals, minTransversals, hτ]

end FlipReduction

section UniformKCNF

/-- Padding a single short clause `c` of width `k' < k` by all positive subsets `S` of size
`k - k'` disjoint from `c`'s variables (`sections/preliminaries.tex:99-105`). -/
noncomputable def padClause {n : ℕ} (k : ℕ) (c : Clause (Fin n)) : CNF (Fin n) :=
  let used : Finset (Fin n) := (c.map Prod.fst).toFinset
  let avail : Finset (Fin n) := Finset.univ \ used
  (avail.powersetCard (k - c.length)).toList.map fun S ↦
    c ++ S.toList.map fun v ↦ (v, true)

private lemma padClause_clause_props {n k : ℕ} {c : Clause (Fin n)}
    (hc_len : c.length ≤ k) (hc_nd : ClauseDistinctVars c) {c' : Clause (Fin n)}
    (hc' : c' ∈ padClause k c) :
    c'.length = k ∧ ClauseDistinctVars c' ∧
      (IsMonotoneClause c → IsMonotoneClause c') := by
  simp only [padClause, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hc'
  obtain ⟨S, ⟨hS_sub, hS_card⟩, rfl⟩ := hc'
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, Finset.length_toList, hS_card]
    omega
  · rw [ClauseDistinctVars, List.map_append, List.map_map]
    have hmap : (Prod.fst ∘ fun v : Fin n ↦ (v, true)) = id := rfl
    rw [hmap, List.map_id, List.nodup_append]
    refine ⟨hc_nd, S.nodup_toList, ?_⟩
    intro v hv1 w hw2 heq
    subst heq
    have hv_mem : v ∈ S := Finset.mem_toList.mp hw2
    have hv_not : v ∉ (c.map Prod.fst).toFinset := (Finset.mem_sdiff.mp (hS_sub hv_mem)).2
    exact hv_not (List.mem_toFinset.mpr hv1)
  · intro hM l hl
    rw [List.mem_append] at hl
    rcases hl with hl | hl
    · exact hM l hl
    · rw [List.mem_map] at hl
      obtain ⟨v, _, rfl⟩ := hl
      rfl

private lemma eval_padClause_of_eval {n k : ℕ} (c : Clause (Fin n)) (α : Fin n → Bool)
    (hc : c.eval α = true) : (padClause k c).eval α = true := by
  rw [CNF.eval_eq_true_iff]
  intro c' hc'
  simp only [padClause, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hc'
  obtain ⟨S, _, rfl⟩ := hc'
  rw [Clause.eval_eq_true_iff] at hc ⊢
  obtain ⟨l, hl, hval⟩ := hc
  exact ⟨l, List.mem_append_left _ hl, hval⟩

private lemma card_ge_of_padClause_not_eval {n k : ℕ} {c : Clause (Fin n)}
    (hc_len : c.length ≤ k) (hc_nd : ClauseDistinctVars c)
    {S : Finset (Fin n)} (hpad : (padClause k c).eval (assignmentOfFinset S) = true)
    (hc_false : c.eval (assignmentOfFinset S) ≠ true) :
    n < S.card + k := by
  set used : Finset (Fin n) := (c.map Prod.fst).toFinset
  set avail : Finset (Fin n) := Finset.univ \ used
  set zeros : Finset (Fin n) := avail \ S
  have hused_card : used.card = c.length := by
    rw [List.toFinset_card_of_nodup hc_nd, List.length_map]
  have havail_card : avail.card = n - c.length := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hused_card]
  have hzeros_lt : zeros.card < k - c.length := by
    by_contra hge
    push Not at hge
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
    have hT_avail : T ⊆ avail := hT_sub.trans Finset.sdiff_subset
    have hmem : (c ++ T.toList.map fun v ↦ (v, true)) ∈ padClause k c := by
      simp only [padClause, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨T, ⟨hT_avail, hT_card⟩, rfl⟩
    have hsat := (CNF.eval_eq_true_iff _ _).mp hpad _ hmem
    rw [Clause.eval_eq_true_iff] at hsat
    obtain ⟨l, hl, hval⟩ := hsat
    rw [List.mem_append] at hl
    rcases hl with hl | hl
    · exact hc_false ((Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, hval⟩)
    · rw [List.mem_map] at hl
      obtain ⟨v, hvT, rfl⟩ := hl
      have hv_zeros : v ∈ zeros := hT_sub (Finset.mem_toList.mp hvT)
      have hv_notS : v ∉ S := (Finset.mem_sdiff.mp hv_zeros).2
      simp [assignmentOfFinset, hv_notS] at hval
  have hle : avail.card ≤ zeros.card + S.card := by
    have hsub : avail ⊆ zeros ∪ S := fun v hv ↦ by
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_right _ hvS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc_le_n : c.length ≤ n := by
    have hcard : used.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ used
    omega
  omega

/-- **Proposition `prop:monotone-k-cnf-uniform` (`sections/preliminaries.tex:87-106`)**:
For every clean `k`-CNF `F` over `Fin n` that is satisfiable with `τ(F) + k ≤ n`, there exists
a uniform `k`-CNF `G` (every clause has exact width `k` and distinct variables) such that
`τ(G) = τ(F)`, every transversal of `F` is a transversal of `G` (and in fact `Γ(G) = Γ(F)`),
and if `F` is monotone then `G` is monotone. -/
theorem exists_uniform_kCNF {n k : ℕ} {F : CNF (Fin n)}
    (hClean : IsCleanKCNF k F) (hSat : F.Satisfiable)
    (hτ : transversalNumber F + k ≤ n) :
    ∃ G : CNF (Fin n),
      IsUniformKCNF k G ∧
      G.Satisfiable ∧
      transversalNumber G = transversalNumber F ∧
      (∀ S : Finset (Fin n), IsTransversal F S → IsTransversal G S) ∧
      minTransversals G = minTransversals F ∧
      (IsMonotoneCNF F → IsMonotoneCNF G) := by
  let G : CNF (Fin n) := F.flatMap (padClause k)
  have hUnif : IsUniformKCNF k G := by
    intro c' hc'
    rw [List.mem_flatMap] at hc'
    obtain ⟨c, hcF, hc'pad⟩ := hc'
    have hprops := padClause_clause_props (hClean c hcF).1 (hClean c hcF).2 hc'pad
    exact ⟨hprops.1, hprops.2.1⟩
  have hMono : IsMonotoneCNF F → IsMonotoneCNF G := by
    intro hM c' hc'
    rw [List.mem_flatMap] at hc'
    obtain ⟨c, hcF, hc'pad⟩ := hc'
    exact (padClause_clause_props (hClean c hcF).1 (hClean c hcF).2 hc'pad).2.2 (hM c hcF)
  have hIncl : ∀ S : Finset (Fin n), IsTransversal F S → IsTransversal G S := by
    intro S hS
    rw [IsTransversal, CNF.eval_flatMap_eq_true_iff]
    intro c hcF
    exact eval_padClause_of_eval c _ ((CNF.eval_eq_true_iff _ _).mp hS c hcF)
  have hLarge : ∀ S : Finset (Fin n), IsTransversal G S → ¬ IsTransversal F S →
      n < S.card + k := by
    intro S hSG hnotF
    rw [IsTransversal, CNF.eval_eq_true_iff] at hnotF
    push Not at hnotF
    obtain ⟨c, hcF, hc_false⟩ := hnotF
    have hpad : (padClause k c).eval (assignmentOfFinset S) = true :=
      (CNF.eval_flatMap_eq_true_iff _ _ _).mp hSG c hcF
    exact card_ge_of_padClause_not_eval (hClean c hcF).1 (hClean c hcF).2 hpad hc_false
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_transversal_card_eq_transversalNumber hSat
  have hGSat : G.Satisfiable := ⟨assignmentOfFinset S₀, hIncl S₀ hS₀⟩
  have hτG : transversalNumber G = transversalNumber F := by
    refine transversalNumber_eq_of_bounds (fun S hSG ↦ ?_) ⟨S₀, hIncl S₀ hS₀, hS₀card⟩
    by_cases hSF : IsTransversal F S
    · exact transversalNumber_le_card hSF
    · have hge := hLarge S hSG hSF
      omega
  have hΓ : minTransversals G = minTransversals F := by
    ext S
    simp only [mem_minTransversals, hτG]
    constructor
    · rintro ⟨hSG, hcard⟩
      refine ⟨?_, hcard⟩
      by_contra hnotF
      have hge := hLarge S hSG hnotF
      omega
    · rintro ⟨hSF, hcard⟩
      exact ⟨hIncl S hSF, hcard⟩
  exact ⟨G, hUnif, hGSat, hτG, hIncl, hΓ, hMono⟩

end UniformKCNF

section Sigma3Circuits

/-- A depth-3 alternating formula `C : AltFormula n 3` (disjunction of CNFs) is a `Σ^k_3` circuit
when every CNF in `C` is a `k`-CNF (`sections/introduction.tex:19-20`). -/
@[expose] def IsSigma3k (k : ℕ) {n : ℕ} (C : AltFormula n 3) : Prop :=
  ∀ F ∈ C, IsKCNF k F

/-- A depth-3 alternating formula `C` computes a Boolean function `f` as an Or-And-Or (`Σ_3`)
circuit when `AltFormula.eval .or C x = f x` for all `x`. -/
@[expose] def ComputesSigma3 {n : ℕ} (C : AltFormula n 3) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, AltFormula.eval .or C x = f x

theorem eval_or_altFormula3_eq_true_iff {n : ℕ} (C : AltFormula n 3) (x : BitString n) :
    AltFormula.eval .or C x = true ↔ ∃ F ∈ C, CNF.eval x F = true := by
  change (C.any fun F : CNF (Fin n) ↦ CNF.eval x F) = true ↔ _
  exact List.any_eq_true

/-- **Proposition 1, Part (1) (`sections/introduction.tex:122-143`)**:
If every `k`-CNF on `n` variables with no satisfying assignment of Hamming weight `< ⌈n/2⌉` has
at most `B` satisfying assignments of Hamming weight `⌈n/2⌉` (for instance, `B` is an upper bound
on the expected running time of any randomized algorithm for `Enum(k, ⌈n/2⌉)`), then every
`Σ^k_3` circuit `C` computing `Cslib.majority n` has at least `choose n ⌈n/2⌉ / B` CNFs. -/
theorem sigma3k_majority_lower_bound_of_enum_bound {n k : ℕ} {B : ℝ} (hB : 0 < B)
    (hEnum : ∀ F : CNF (Fin n), IsKCNF k F →
      (∀ x : BitString n, CNF.eval x F = true → (n + 1) / 2 ≤ weight x) →
      (#{x : BitString n | CNF.eval x F = true ∧ weight x = (n + 1) / 2} : ℝ) ≤ B)
    {C : AltFormula n 3} (hC_k : IsSigma3k k C) (hC_maj : ComputesSigma3 C (majority n)) :
    ((n.choose ((n + 1) / 2) : ℝ) / B) ≤ (C.length : ℝ) := by
  rw [div_le_iff₀ hB]
  set t := (n + 1) / 2
  have hcover : weightLayer n t ⊆
      (C.toFinset).biUnion fun F : CNF (Fin n) ↦ Finset.univ.filter fun x : BitString n ↦
        CNF.eval x F = true ∧ weight x = t := by
    intro x hx
    rw [mem_weightLayer] at hx
    have hmaj : majority n x = true := majority_eq_true_iff.mpr hx.ge
    have hev : AltFormula.eval .or C x = true := (hC_maj x).trans hmaj
    rw [eval_or_altFormula3_eq_true_iff] at hev
    obtain ⟨F, hFC, hFx⟩ := hev
    exact Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr hFC,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hFx, hx⟩⟩
  have hcard_nat : n.choose t ≤
      ∑ F ∈ C.toFinset, #{x : BitString n | CNF.eval x F = true ∧ weight x = t} := by
    rw [← card_weightLayer n t]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard_real : (n.choose t : ℝ) ≤
      ∑ F ∈ C.toFinset, (#{x : BitString n | CNF.eval x F = true ∧ weight x = t} : ℝ) := by
    exact_mod_cast hcard_nat
  have hterm : ∀ F ∈ C.toFinset,
      (#{x : BitString n | CNF.eval x F = true ∧ weight x = t} : ℝ) ≤ B := by
    intro F hF
    have hFC : F ∈ C := List.mem_toFinset.mp hF
    refine hEnum F (hC_k F hFC) fun x hFx ↦ ?_
    have hev : AltFormula.eval .or C x = true :=
      (eval_or_altFormula3_eq_true_iff C x).mpr ⟨F, hFC, hFx⟩
    exact majority_eq_true_iff.mp ((hC_maj x).symm.trans hev)
  calc
    (n.choose t : ℝ)
      ≤ ∑ F ∈ C.toFinset, (#{x : BitString n | CNF.eval x F = true ∧ weight x = t} : ℝ) :=
        hcard_real
    _ ≤ ∑ _F ∈ C.toFinset, B := Finset.sum_le_sum hterm
    _ = (C.toFinset.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C.length : ℝ) * B := by
      gcongr
      exact_mod_cast List.toFinset_card_le C

/-- Restrict a literal on `Fin (n + 1)` by fixing the last coordinate `Fin.last n` to `true`:
returns `none` if the literal is satisfied (`(last, true)`), `some none` if falsified
(`(last, false)`), or `some (some l')` for an earlier variable. -/
private def restrictLastLiteral {n : ℕ} (l : Literal (Fin (n + 1))) :
    Option (Option (Literal (Fin n))) :=
  Fin.lastCases (if l.2 then none else some none) (fun i ↦ some (some (i, l.2))) l.1

/-- Restrict a clause on `Fin (n + 1)` by setting the last variable to `true`: returns `none` if
the clause becomes satisfied, or `some c'` with `c'.length ≤ c.length`. -/
private def restrictLastClause {n : ℕ} : Clause (Fin (n + 1)) → Option (Clause (Fin n))
  | [] => some []
  | l :: cs =>
    match restrictLastLiteral l, restrictLastClause cs with
    | none, _ => none
    | _, none => none
    | some none, some c' => some c'
    | some (some l'), some c' => some (l' :: c')

/-- Restrict a CNF on `Fin (n + 1)` by setting the last variable to `true`. -/
def restrictLastTrueCNF {n : ℕ} (F : CNF (Fin (n + 1))) : CNF (Fin n) :=
  F.filterMap restrictLastClause

/-- Restrict a `Σ_3` circuit on `Fin (n + 1)` by setting the last variable to `true`. -/
def restrictLastTrueSigma3 {n : ℕ} (C : AltFormula (n + 1) 3) : AltFormula n 3 :=
  C.map restrictLastTrueCNF

private lemma eval_restrictLastClause {n : ℕ} (c : Clause (Fin (n + 1))) (x : BitString n) :
    match restrictLastClause c with
    | none => c.eval (Fin.snoc x true) = true
    | some c' => c'.eval x = c.eval (Fin.snoc x true) ∧ c'.length ≤ c.length := by
  induction c with
  | nil => simp [restrictLastClause]
  | cons l cs ih =>
    rcases l with ⟨idx, pol⟩
    cases hcs : restrictLastClause cs with
    | none =>
      rw [hcs] at ih
      refine Fin.lastCases ?_ ?_ idx
      · cases pol <;> simp [restrictLastClause, restrictLastLiteral, hcs, ih]
      · intro i; simp [restrictLastClause, restrictLastLiteral, hcs, ih]
    | some c' =>
      rw [hcs] at ih
      obtain ⟨heval, hlen⟩ := ih
      refine Fin.lastCases ?_ ?_ idx
      · cases pol with
        | true =>
          simp [restrictLastClause, restrictLastLiteral, hcs]
        | false =>
          simp only [restrictLastClause, restrictLastLiteral, Fin.lastCases_last,
            Bool.false_eq_true, ↓reduceIte, hcs, Clause.eval_cons, Literal.eval_mk,
            Fin.snoc_last, List.length_cons]
          exact ⟨by simpa using heval, Nat.le_succ_of_le hlen⟩
      · intro i
        simp only [restrictLastClause, restrictLastLiteral, Fin.lastCases_castSucc, hcs,
          Clause.eval_cons, Literal.eval_mk, Fin.snoc_castSucc, heval, List.length_cons,
          Nat.add_le_add_iff_right]
        exact ⟨trivial, hlen⟩

theorem eval_restrictLastTrueCNF {n : ℕ} (F : CNF (Fin (n + 1))) (x : BitString n) :
    CNF.eval x (restrictLastTrueCNF F) = CNF.eval (Fin.snoc x true) F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [restrictLastTrueCNF, List.filterMap_cons]
    have hc := eval_restrictLastClause c x
    cases hrc : restrictLastClause c with
    | none =>
      rw [hrc] at hc
      rw [CNF.eval_cons, hc, Bool.true_and, ← restrictLastTrueCNF, ih]
    | some c' =>
      rw [hrc] at hc
      rw [CNF.eval_cons, CNF.eval_cons, hc.1, ← restrictLastTrueCNF, ih]

theorem isKCNF_restrictLastTrueCNF {n k : ℕ} {F : CNF (Fin (n + 1))} (hF : IsKCNF k F) :
    IsKCNF k (restrictLastTrueCNF F) := by
  intro c' hc'
  rw [restrictLastTrueCNF, List.mem_filterMap] at hc'
  obtain ⟨c, hcF, hrc⟩ := hc'
  have hprop := eval_restrictLastClause c (fun _ ↦ false)
  rw [hrc] at hprop
  exact hprop.2.trans (hF c hcF)

/-- Restricting the last variable of a `Σ^k_3` circuit computing `majority (2 * m + 1)` to `true`
yields a `Σ^k_3` circuit of the exact same length computing `majority (2 * m)`. -/
theorem restrictLastTrueSigma3_majority {m k : ℕ} {C : AltFormula (2 * m + 1) 3}
    (hC_k : IsSigma3k k C) (hC_maj : ComputesSigma3 C (majority (2 * m + 1))) :
    IsSigma3k k (restrictLastTrueSigma3 C) ∧
      (restrictLastTrueSigma3 C).length = C.length ∧
      ComputesSigma3 (restrictLastTrueSigma3 C) (majority (2 * m)) := by
  refine ⟨?_, List.length_map _, fun x ↦ ?_⟩
  · intro F' hF'
    rw [restrictLastTrueSigma3, List.mem_map] at hF'
    obtain ⟨F, hFC, rfl⟩ := hF'
    exact isKCNF_restrictLastTrueCNF (hC_k F hFC)
  · rw [Bool.eq_iff_iff, eval_or_altFormula3_eq_true_iff]
    have hsnoc : AltFormula.eval .or C (Fin.snoc x true) = majority (2 * m + 1) (Fin.snoc x true) :=
      hC_maj (Fin.snoc x true)
    have hwt : weight (Fin.snoc x true) = weight x + 1 := by
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat, Fin.sum_univ_castSucc]
      simp [Fin.snoc]
    have hmaj_eq : majority (2 * m + 1) (Fin.snoc x true) = majority (2 * m) x := by
      rw [Bool.eq_iff_iff, majority_eq_true_iff, majority_eq_true_iff, hwt]
      omega
    rw [← hmaj_eq, ← hsnoc, eval_or_altFormula3_eq_true_iff]
    constructor
    · rintro ⟨F', hF', hF'x⟩
      rw [restrictLastTrueSigma3, List.mem_map] at hF'
      obtain ⟨F, hFC, rfl⟩ := hF'
      rw [eval_restrictLastTrueCNF] at hF'x
      exact ⟨F, hFC, hF'x⟩
    · rintro ⟨F, hFC, hFx⟩
      refine ⟨restrictLastTrueCNF F, List.mem_map.mpr ⟨F, hFC, rfl⟩, ?_⟩
      rwa [eval_restrictLastTrueCNF]

end Sigma3Circuits

section KSATReduction

/-- **Proposition 1, Part (2) (`sections/introduction.tex:126, 144-145`)**:
A satisfiability oracle for `k`-SAT reduces to calling an `Enum(k, t)` solver from `0^n` and `1^n`
for `t = 1, ..., ⌊n/2⌋` (after checking `t = 0`): if `enumSolver` returns all satisfying
assignments at distance `t` from `α` whenever none exist at distance `< t`, then scanning
`t = 0, 1, ..., ⌊n/2⌋` from `0^n` and from `1^n` decides satisfiability of any `k`-CNF `F` over
`Fin n` with total cost at most `2 * (1 + ∑ t ∈ Icc 1 (n / 2), b t)`. -/
def ksatSearchFrom {n : ℕ} (F : CNF (Fin n)) (α : BitString n)
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n)) : Bool :=
  F.eval α || (List.range (n / 2)).any fun i ↦ !(enumSolver F α (i + 1)).isEmpty

/-- Deciding `k`-SAT by running `ksatSearchFrom` from both `0^n` and `1^n`. -/
def ksatDecideFromEnum {n : ℕ} (F : CNF (Fin n))
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n)) : Bool :=
  ksatSearchFrom F (fun _ ↦ false) enumSolver || ksatSearchFrom F (fun _ ↦ true) enumSolver

/-- Total cost bound of `ksatDecideFromEnum` given a per-call cost `b t` for `Enum(k, t)`. -/
def ksatCostFromEnum (n : ℕ) (b : ℕ → ℝ) : ℝ :=
  2 * (1 + ∑ t ∈ Finset.Icc 1 (n / 2), b t)

private lemma ksatSearchFrom_eq_true_iff {n k : ℕ} {F : CNF (Fin n)} (hF : IsKCNF k F)
    (α : BitString n)
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n))
    (hSound : ∀ F' α' t, IsKCNF k F' →
      (∀ β, F'.eval β = true → t ≤ hammingDist β α') →
      ∀ β, β ∈ enumSolver F' α' t ↔ F'.eval β = true ∧ hammingDist β α' = t) :
    ksatSearchFrom F α enumSolver = true ↔
      ∃ β : BitString n, F.eval β = true ∧ hammingDist β α ≤ n / 2 := by
  constructor
  · intro h
    simp only [ksatSearchFrom, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.not_eq_true'] at h
    rcases h with hα | ⟨i, hi, hne⟩
    · exact ⟨α, hα, by simp⟩
    · by_cases hlt : ∃ β, F.eval β = true ∧ hammingDist β α < i + 1
      · obtain ⟨β, hβ, hd⟩ := hlt
        exact ⟨β, hβ, by omega⟩
      · push Not at hlt
        obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp hne)
        have hspec := (hSound F α (i + 1) hF hlt β).mp hβ
        exact ⟨β, hspec.1, by omega⟩
  · rintro ⟨β, hβ, hdist⟩
    by_cases h0 : F.eval α = true
    · simp [ksatSearchFrom, h0]
    · classical
      let S : Finset ℕ := (Finset.range (n / 2 + 1)).filter fun d ↦
        ∃ γ : BitString n, F.eval γ = true ∧ hammingDist γ α = d
      have hSne : S.Nonempty := ⟨hammingDist β α, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), β, hβ, rfl⟩⟩
      set d₀ := S.min' hSne
      have hd₀_mem := Finset.min'_mem S hSne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hd₀_mem
      obtain ⟨hd₀_le, γ₀, hγ₀, hd₀_eq⟩ := hd₀_mem
      have hd₀_le_half : d₀ ≤ n / 2 := Nat.lt_succ_iff.mp hd₀_le
      have hd₀_pos : 0 < d₀ := by
        by_contra hzero
        have hd0 : d₀ = 0 := by omega
        have heq : γ₀ = α := hammingDist_eq_zero.mp (hd₀_eq.trans hd0)
        exact h0 (heq ▸ hγ₀)
      have h_none_lt : ∀ γ : BitString n, F.eval γ = true → d₀ ≤ hammingDist γ α := by
        intro γ hγ
        by_contra hlt
        push Not at hlt
        have hmem : hammingDist γ α ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), γ, hγ, rfl⟩
        have hmin := Finset.min'_le S _ hmem
        omega
      have hγ_in : γ₀ ∈ enumSolver F α d₀ :=
        (hSound F α d₀ hF h_none_lt γ₀).mpr ⟨hγ₀, hd₀_eq⟩
      simp only [ksatSearchFrom, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        Bool.not_eq_true', List.isEmpty_eq_false_iff]
      refine Or.inr ⟨d₀ - 1, by omega, ?_⟩
      have hsub : d₀ - 1 + 1 = d₀ := by omega
      rw [hsub]
      exact List.ne_nil_of_mem hγ_in

/-- Correctness of `ksatDecideFromEnum`: under a sound `Enum(k, t)` oracle, scanning from `0^n`
and `1^n` up to radius `⌊n/2⌋` decides `F.Satisfiable` (`sections/introduction.tex:144-145`). -/
theorem ksatDecideFromEnum_eq_true_iff {n k : ℕ} {F : CNF (Fin n)} (hF : IsKCNF k F)
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n))
    (hSound : ∀ F' α' t, IsKCNF k F' →
      (∀ β, F'.eval β = true → t ≤ hammingDist β α') →
      ∀ β, β ∈ enumSolver F' α' t ↔ F'.eval β = true ∧ hammingDist β α' = t) :
    ksatDecideFromEnum F enumSolver = true ↔ F.Satisfiable := by
  rw [ksatDecideFromEnum, Bool.or_eq_true,
    ksatSearchFrom_eq_true_iff hF _ enumSolver hSound,
    ksatSearchFrom_eq_true_iff hF _ enumSolver hSound]
  constructor
  · rintro (⟨β, hβ, _⟩ | ⟨β, hβ, _⟩)
    · exact ⟨β, hβ⟩
    · exact ⟨β, hβ⟩
  · rintro ⟨β, hβ⟩
    have hd0 : hammingDist β (fun _ ↦ false) = weight β := by
      rw [weight_eq_hammingNorm]; rfl
    have hd1 : hammingDist β (fun _ ↦ true) = n - weight β := by
      have hsum : hammingDist β (fun _ ↦ true) + weight β = n := by
        have h := weight_not_add β
        simp only [Fintype.card_fin] at h
        have h' : hammingDist β (fun _ ↦ true) = weight (fun i ↦ !β i) := by
          rw [← hammingDist_xorAssign_right (fun i ↦ !β i) (fun _ ↦ true)]
          congr 1
          funext i
          unfold xorAssign
          dsimp only
          cases β i <;> rfl
        omega
      omega
    have hle : weight β ≤ n := weight_le_length β
    by_cases hw : weight β ≤ n / 2
    · exact Or.inl ⟨β, hβ, by omega⟩
    · exact Or.inr ⟨β, hβ, by omega⟩

end KSATReduction

section MajBlockLowerBound

/-- The block-majority monotone `k`-CNF `Maj_{n, k}` on `m` disjoint blocks of size `2 * (k - 1)`:
each block contains all positive clauses of width `k` (`sections/introduction.tex:148-155`). -/
noncomputable def majBlockCNF (m k : ℕ) : CNF (Fin m × Fin (2 * (k - 1))) :=
  (Finset.univ : Finset (Fin m)).toList.flatMap fun b ↦
    ((Finset.univ : Finset (Fin (2 * (k - 1)))).powersetCard k).toList.map fun A ↦
      A.toList.map fun j ↦ ((b, j), true)

theorem isKCNF_majBlockCNF (m k : ℕ) : IsKCNF k (majBlockCNF m k) := by
  intro c hc
  simp only [majBlockCNF, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_powersetCard] at hc
  obtain ⟨_, _, A, ⟨_, hAcard⟩, rfl⟩ := hc
  simp [hAcard]

theorem isMonotoneCNF_majBlockCNF (m k : ℕ) : IsMonotoneCNF (majBlockCNF m k) := by
  intro c hc l hl
  simp only [majBlockCNF, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_powersetCard] at hc
  obtain ⟨_, _, A, _, rfl⟩ := hc
  rw [List.mem_map] at hl
  obtain ⟨_, _, rfl⟩ := hl
  rfl

/-- The coordinates selected in block `b` by a subset `S ⊆ Fin m × Fin r`. -/
def blockSlice {m r : ℕ} (S : Finset (Fin m × Fin r)) (b : Fin m) : Finset (Fin r) :=
  Finset.univ.filter fun j ↦ (b, j) ∈ S

private lemma card_eq_sum_blockSlice {m r : ℕ} (S : Finset (Fin m × Fin r)) :
    S.card = ∑ b : Fin m, (blockSlice S b).card := by
  have h : S = Finset.univ.biUnion fun b : Fin m ↦ (blockSlice S b).map
      ⟨fun j ↦ (b, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨b, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      blockSlice, Finset.mem_filter]
    constructor
    · intro hbj; exact ⟨b, j, hbj, rfl⟩
    · rintro ⟨_, _, h, heq⟩; cases heq; exact h
  conv_lhs => rw [h]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact Finset.card_map _
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).1.symm

theorem isTransversal_majBlockCNF_iff {m k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Fin m × Fin (2 * (k - 1)))) :
    IsTransversal (majBlockCNF m k) S ↔ ∀ b : Fin m, k - 1 ≤ (blockSlice S b).card := by
  rw [isTransversal_monotone_iff (isMonotoneCNF_majBlockCNF m k)]
  constructor
  · intro h b
    by_contra hlt
    push Not at hlt
    have hcomp : k ≤ (Finset.univ \ blockSlice S b).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcomp
    have hc : (A.toList.map fun j ↦ ((b, j), true)) ∈ majBlockCNF m k := by
      simp only [majBlockCNF, List.mem_flatMap, List.mem_map, Finset.mem_toList,
        Finset.mem_powersetCard]
      exact ⟨b, Finset.mem_univ b, A, ⟨Finset.subset_univ A, hAcard⟩, rfl⟩
    obtain ⟨v, hvmem, hvS⟩ := h _ hc
    rw [List.mem_map] at hvmem
    obtain ⟨j, hjA, hv_eq⟩ := hvmem
    have hv_eq' : (b, j) = v := (Prod.mk.inj hv_eq).1
    subst hv_eq'
    have hj_not : j ∉ blockSlice S b :=
      (Finset.mem_sdiff.mp (hAsub (Finset.mem_toList.mp hjA))).2
    exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvS⟩)
  · intro h c hc
    simp only [majBlockCNF, List.mem_flatMap, List.mem_map, Finset.mem_toList,
      Finset.mem_powersetCard] at hc
    obtain ⟨b, _, A, ⟨_, hAcard⟩, rfl⟩ := hc
    have hne : (A ∩ blockSlice S b).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint A (blockSlice S b) := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hle := Finset.card_le_univ (A ∪ blockSlice S b)
      rw [Finset.card_union_of_disjoint hdisj, hAcard, Fintype.card_fin] at hle
      have hb := h b
      omega
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_inter] at hj
    exact ⟨(b, j), List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj.1, rfl⟩,
      (Finset.mem_filter.mp hj.2).2⟩

/-- The transversal number of `Maj_{n, k}` on `m` blocks of size `2(k-1)` is `m * (k - 1) = n / 2`
(`sections/introduction.tex:151-154`). -/
theorem transversalNumber_majBlockCNF {m k : ℕ} (hk : 2 ≤ k) :
    transversalNumber (majBlockCNF m k) = m * (k - 1) := by
  refine transversalNumber_eq_of_bounds (fun S hS ↦ ?_) ?_
  · rw [card_eq_sum_blockSlice]
    have h := (isTransversal_majBlockCNF_iff hk S).mp hS
    calc
      m * (k - 1) = ∑ _b : Fin m, (k - 1) := by simp
      _ ≤ ∑ b : Fin m, (blockSlice S b).card := Finset.sum_le_sum fun b _ ↦ h b
  · let A₀ : Finset (Fin (2 * (k - 1))) :=
      Finset.univ.filter fun j ↦ j.val < k - 1
    have hA₀ : A₀.card = k - 1 := by
      have hbij : A₀.card = (Finset.range (k - 1)).card := by
        refine Finset.card_nbij' (fun j ↦ j.val)
          (fun i ↦ if hi : i < 2 * (k - 1) then ⟨i, hi⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro i hi
          have hilt : i < k - 1 := Finset.mem_range.mp hi
          have hlt2 : i < 2 * (k - 1) := by omega
          simp [A₀, hlt2, hilt]
        · intro j hj
          have hilt : j.val < k - 1 := (Finset.mem_filter.mp hj).2
          have hlt2 : j.val < 2 * (k - 1) := by omega
          simp [hlt2]
        · intro i hi
          have hilt : i < k - 1 := Finset.mem_range.mp hi
          have hlt2 : i < 2 * (k - 1) := by omega
          simp [hlt2]
      simpa using hbij
    let S₀ : Finset (Fin m × Fin (2 * (k - 1))) := Finset.univ ×ˢ A₀
    have hslice : ∀ b : Fin m, blockSlice S₀ b = A₀ := fun b ↦ by
      ext j; simp [blockSlice, S₀]
    refine ⟨S₀, (isTransversal_majBlockCNF_iff hk S₀).mpr fun b ↦ by rw [hslice, hA₀], ?_⟩
    rw [card_eq_sum_blockSlice]
    simp [hslice, hA₀]

/-- Exact count of minimum-size transversals of `Maj_{n, k}`:
`#Γ(Maj_{n, k}) = choose (2(k-1)) (k-1) ^ m`, giving `6 ^ m` for `k = 3`
(`sections/introduction.tex:153-155, 188`). -/
theorem numMinTransversals_majBlockCNF {m k : ℕ} (hk : 2 ≤ k) :
    numMinTransversals (majBlockCNF m k) = ((2 * (k - 1)).choose (k - 1)) ^ m := by
  rw [numMinTransversals]
  set P := (Finset.univ : Finset (Fin (2 * (k - 1)))).powersetCard (k - 1)
  have hcardP : P.card = (2 * (k - 1)).choose (k - 1) := by
    simp [P]
  have hpi : Fintype.card (Fin m → {A : Finset (Fin (2 * (k - 1))) // A ∈ P}) =
      ((2 * (k - 1)).choose (k - 1)) ^ m := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.card_coe, hcardP]
  rw [← hpi, ← Finset.card_univ]
  let fwd : Finset (Fin m × Fin (2 * (k - 1))) →
      Fin m → {A : Finset (Fin (2 * (k - 1))) // A ∈ P} :=
    fun S b ↦
      if h : blockSlice S b ∈ P then ⟨blockSlice S b, h⟩
      else ⟨(Finset.univ.powersetCard (k - 1)).toList.head (by
        have hne : P.Nonempty :=
          Finset.card_pos.mp (by rw [hcardP]; exact Nat.choose_pos (by omega))
        exact List.ne_nil_of_mem (Finset.mem_toList.mpr hne.choose_spec)),
        Finset.mem_toList.mp (List.head_mem _)⟩
  refine Finset.card_nbij' fwd
    (fun f ↦ Finset.univ.filter fun p : Fin m × Fin (2 * (k - 1)) ↦ p.2 ∈ (f p.1).1)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro f _
    dsimp only
    rw [Finset.mem_coe, mem_minTransversals, transversalNumber_majBlockCNF hk]
    have hslice : ∀ b, blockSlice
        (Finset.univ.filter fun p : Fin m × Fin (2 * (k - 1)) ↦ p.2 ∈ (f p.1).1) b = (f b).1 := by
      intro b; ext j; simp [blockSlice]
    have hcards : ∀ b, (f b).1.card = k - 1 := fun b ↦ (Finset.mem_powersetCard.mp (f b).2).2
    refine ⟨(isTransversal_majBlockCNF_iff hk _).mpr fun b ↦ by rw [hslice, hcards], ?_⟩
    rw [card_eq_sum_blockSlice]
    simp [hslice, hcards]
  · intro S hS
    dsimp only
    rw [Finset.mem_coe, mem_minTransversals, transversalNumber_majBlockCNF hk] at hS
    have hge := (isTransversal_majBlockCNF_iff hk S).mp hS.1
    have hsum : ∑ b : Fin m, (blockSlice S b).card = ∑ _b : Fin m, (k - 1) := by
      rw [← card_eq_sum_blockSlice, hS.2]; simp
    have heq : ∀ b : Fin m, (blockSlice S b).card = k - 1 := by
      intro b
      by_contra hne
      have hgt : k - 1 < (blockSlice S b).card := lt_of_le_of_ne (hge b) (Ne.symm hne)
      have hlt := Finset.sum_lt_sum (fun b' _ ↦ hge b') ⟨b, Finset.mem_univ b, hgt⟩
      omega
    ext ⟨b, j⟩
    have hmemP : blockSlice S b ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heq b⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, fwd, hmemP, ↓reduceDIte]
    simp [blockSlice]
  · intro f _
    dsimp only
    funext b
    have hslice : blockSlice
        (Finset.univ.filter fun p : Fin m × Fin (2 * (k - 1)) ↦ p.2 ∈ (f p.1).1) b = (f b).1 := by
      ext j; simp [blockSlice]
    have hmemP : blockSlice
        (Finset.univ.filter fun p : Fin m × Fin (2 * (k - 1)) ↦ p.2 ∈ (f p.1).1) b ∈ P := by
      rw [hslice]; exact (f b).2
    simp only [fwd, hmemP, ↓reduceDIte]
    exact Subtype.ext hslice

/-- Specialization of `numMinTransversals_majBlockCNF` to `k = 3`: `Maj_{4m, 3}` has `6 ^ m`
minimum-size transversals (`sections/introduction.tex:188`). -/
theorem numMinTransversals_majBlockCNF_three (m : ℕ) :
    numMinTransversals (majBlockCNF m 3) = 6 ^ m := by
  rw [numMinTransversals_majBlockCNF (m := m) (k := 3) (by omega)]
  have h42 : (2 * (3 - 1)).choose (3 - 1) = 6 := by decide
  rw [h42]

end MajBlockLowerBound

end Papers.arxiv_2403_09134
