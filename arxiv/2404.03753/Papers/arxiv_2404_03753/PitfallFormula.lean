module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxiao Li, Charlie Liu, Jonathan Chung,
   Zhengyang Lu, Piyush Jha, Vijay Ganesh, "A Reinforcement Learning based Reset Policy for CDCL
   SAT Solvers", arXiv:2404.03753, https://arxiv.org/abs/2404.03753. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03753.CDCLSolver
public import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Pitfall Formulas: Construction, Polynomial Resolution Upper Bound, and Hard-Core Lower Bound

Constructs the explicit family of pitfall formulas `pitfallFormula m` over
`Fin (pitfallNumVars m)` (`N = 2 * m * (m + 1) + 2 * m`) combining:
1. A hard unsatisfiable pigeonhole core `Cslib.Logic.PL.CNF.pigeonhole (m + 1) m` requiring
   resolution refutations of size at least `2 ^ (m / 24)`
   (`Cslib.Logic.PL.CNF.two_pow_le_of_refutableInSize_pigeonhole`).
2. A satisfiable pitfall block of `m * (m + 1)` trigger variables that, when decided `false`,
   immediately force a conflict touching all `m * (m + 1)` hard variables and bumping their VSIDS
   activities.
3. A minimally unsatisfiable easy component of `m` two-variable selector blocks possessing a
   linear-size `4 * m + 1` resolution refutation.

## Main definitions

* `Papers.arxiv_2404_03753.pitfallNumVars`, `Papers.arxiv_2404_03753.hardVar`,
  `Papers.arxiv_2404_03753.pitfallVar`, `Papers.arxiv_2404_03753.easySelVar`,
  `Papers.arxiv_2404_03753.easyAuxVar`: variable layout for pitfall formulas.
* `Papers.arxiv_2404_03753.pitfallFormula`: the complete CNF formula `P ++ H ++ E`.

## Main results

* `Papers.arxiv_2404_03753.pitfallFormula_length_le`: polynomial clause count `O(m ^ 4)`.
* `Papers.arxiv_2404_03753.pitfallFormula_refutableInSize`: linear-size resolution refutation
  (`4 * m + 1` lines).
* `Papers.arxiv_2404_03753.pitfallFormula_not_satisfiable`: unsatisfiability of
  `pitfallFormula m`.
* `Papers.arxiv_2404_03753.pitfallFormula_omit_easy_refutable_ge`: any subformula omitting even
  one easy clause `easyClausePos m i₀` requires resolution refutation size at least `2 ^ (m / 24)`.
-/

public section

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

/-! ### Variable layout -/

/-- Number of hard variables (pigeonhole variables `Fin (m + 1) × Fin m`) and also number of
pitfall trigger variables in `pitfallFormula m`. -/
def hardCount (m : ℕ) : ℕ := m * (m + 1)

/-- Total number of variables in `pitfallFormula m`: `2 * m * (m + 1) + 2 * m`. -/
def pitfallNumVars (m : ℕ) : ℕ :=
  hardCount m + hardCount m + m + m

/-- Embedding of pigeonhole variables `Fin (m + 1) × Fin m` into `Fin (pitfallNumVars m)` as indices
`0 .. hardCount m - 1`. -/
def hardVar (m : ℕ) (p : Fin (m + 1) × Fin m) : Fin (pitfallNumVars m) :=
  ⟨p.1.1 * m + p.2.1, by
    have h1 : p.1.1 ≤ m := Nat.lt_succ_iff.mp p.1.2
    have h2 : p.2.1 < m := p.2.2
    have hmul : p.1.1 * m ≤ m * m := Nat.mul_le_mul_right m h1
    unfold pitfallNumVars hardCount
    nlinarith⟩

/-- Index the `i`-th hard variable directly for `i : Fin (hardCount m)`. -/
def hardIdxVar (m : ℕ) (i : Fin (hardCount m)) : Fin (pitfallNumVars m) :=
  ⟨i.1, by
    have hi := i.2
    unfold pitfallNumVars
    omega⟩

/-- Embedding of pitfall trigger variables `Fin (hardCount m)` as indices
`hardCount m .. 2 * hardCount m - 1`. -/
def pitfallVar (m : ℕ) (j : Fin (hardCount m)) : Fin (pitfallNumVars m) :=
  ⟨hardCount m + j.1, by
    have hj := j.2
    unfold pitfallNumVars
    omega⟩

/-- Embedding of easy selector variables `s_i` (`i : Fin m`) as indices
`2 * hardCount m .. 2 * hardCount m + m - 1`. -/
def easySelVar (m : ℕ) (i : Fin m) : Fin (pitfallNumVars m) :=
  ⟨hardCount m + hardCount m + i.1, by
    have hi := i.2
    unfold pitfallNumVars
    omega⟩

/-- Embedding of easy auxiliary variables `a_i` (`i : Fin m`) as indices
`2 * hardCount m + m .. 2 * hardCount m + 2 * m - 1`. -/
def easyAuxVar (m : ℕ) (i : Fin m) : Fin (pitfallNumVars m) :=
  ⟨hardCount m + hardCount m + m + i.1, by
    have hi := i.2
    unfold pitfallNumVars
    omega⟩

/-- `hardVar m` is injective. -/
theorem hardVar_injective (m : ℕ) : Function.Injective (hardVar m) := by
  intro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
  have hval : p₁.1 * m + h₁.1 = p₂.1 * m + h₂.1 := congrArg Fin.val heq
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 h₁)
  have hdiv : p₁.1 = p₂.1 := by
    have h1 := congrArg (· / m) hval
    rw [mul_comm p₁.1 m, mul_comm p₂.1 m, Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt h₁.2, Nat.div_eq_of_lt h₂.2] at h1
    omega
  have hmod : h₁.1 = h₂.1 := by
    rw [hdiv] at hval
    omega
  ext
  · exact hdiv
  · exact hmod

/-- `hardIdxVar m` is injective. -/
theorem hardIdxVar_injective (m : ℕ) : Function.Injective (hardIdxVar m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [hardIdxVar] at this
  exact Fin.ext this

/-- `pitfallVar m` is injective. -/
theorem pitfallVar_injective (m : ℕ) : Function.Injective (pitfallVar m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [pitfallVar] at this
  exact Fin.ext (by omega)

/-- `easySelVar m` is injective. -/
theorem easySelVar_injective (m : ℕ) : Function.Injective (easySelVar m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [easySelVar] at this
  exact Fin.ext (by omega)

/-- `easyAuxVar m` is injective. -/
theorem easyAuxVar_injective (m : ℕ) : Function.Injective (easyAuxVar m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [easyAuxVar] at this
  exact Fin.ext (by omega)

/-- Index characterization of `hardVar m`: every hard variable has index `< hardCount m`. -/
theorem hardVar_val_lt (m : ℕ) (p : Fin (m + 1) × Fin m) :
    (hardVar m p).1 < hardCount m := by
  have h1 : p.1.1 ≤ m := Nat.lt_succ_iff.mp p.1.2
  have h2 : p.2.1 < m := p.2.2
  have hmul : p.1.1 * m ≤ m * m := Nat.mul_le_mul_right m h1
  unfold hardVar hardCount
  dsimp only
  nlinarith

/-- Every index `< hardCount m` is in the range of `hardVar m` (when `0 < m`). -/
theorem exists_hardVar_of_val_lt {m : ℕ} {v : Fin (pitfallNumVars m)}
    (hv : v.1 < hardCount m) : ∃ p : Fin (m + 1) × Fin m, hardVar m p = v := by
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp [hardCount] at hv
  have hq : v.1 / m < m + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    unfold hardCount at hv
    linarith
  refine ⟨(⟨v.1 / m, hq⟩, ⟨v.1 % m, Nat.mod_lt _ hm⟩), ?_⟩
  ext
  simp only [hardVar]
  have := Nat.div_add_mod v.1 m
  linarith

/-- Equation for `hardCount m`. -/
theorem hardCount_eq (m : ℕ) : hardCount m = m * (m + 1) := by
  rfl

/-- Equation for `pitfallNumVars m`. -/
theorem pitfallNumVars_eq (m : ℕ) : pitfallNumVars m = 2 * hardCount m + 2 * m := by
  unfold pitfallNumVars
  omega

/-- Numeric value of `hardIdxVar m i`. -/
theorem hardIdxVar_val (m : ℕ) (i : Fin (hardCount m)) : (hardIdxVar m i).1 = i.1 := by
  rfl

/-- Numeric value of `pitfallVar m j`. -/
theorem pitfallVar_val (m : ℕ) (j : Fin (hardCount m)) :
    (pitfallVar m j).1 = hardCount m + j.1 := by
  rfl

/-- Numeric value of `easySelVar m i`. -/
theorem easySelVar_val (m : ℕ) (i : Fin m) :
    (easySelVar m i).1 = 2 * hardCount m + i.1 := by
  simp only [easySelVar]
  omega

/-- Numeric value of `easyAuxVar m i`. -/
theorem easyAuxVar_val (m : ℕ) (i : Fin m) :
    (easyAuxVar m i).1 = 2 * hardCount m + m + i.1 := by
  simp only [easyAuxVar]
  omega

/-- Every `hardIdxVar m i` has index `< hardCount m`. -/
theorem hardIdxVar_val_lt (m : ℕ) (i : Fin (hardCount m)) :
    (hardIdxVar m i).1 < hardCount m := i.2

/-- Every `pitfallVar m j` lies in `[hardCount m, 2 * hardCount m)`. -/
theorem pitfallVar_val_bounds (m : ℕ) (j : Fin (hardCount m)) :
    hardCount m ≤ (pitfallVar m j).1 ∧ (pitfallVar m j).1 < 2 * hardCount m := by
  simp only [pitfallVar]
  have := j.2
  omega

/-- Every `easySelVar m i` lies in `[2 * hardCount m, 2 * hardCount m + m)`. -/
theorem easySelVar_val_bounds (m : ℕ) (i : Fin m) :
    2 * hardCount m ≤ (easySelVar m i).1 ∧ (easySelVar m i).1 < 2 * hardCount m + m := by
  simp only [easySelVar]
  have := i.2
  omega

/-- Every `easyAuxVar m i` lies in `[2 * hardCount m + m, pitfallNumVars m)`. -/
theorem easyAuxVar_val_bounds (m : ℕ) (i : Fin m) :
    2 * hardCount m + m ≤ (easyAuxVar m i).1 := by
  simp only [easyAuxVar]
  omega

/-- The `Finset` of all hard variables (`v.1 < hardCount m`). -/
def hardVars (m : ℕ) : Finset (Fin (pitfallNumVars m)) :=
  Finset.univ.filter fun v => v.1 < hardCount m

/-- The `Finset` of all pitfall trigger variables. -/
def pitfallVars (m : ℕ) : Finset (Fin (pitfallNumVars m)) :=
  Finset.univ.image (pitfallVar m)

/-- Membership in `hardVars m`. -/
theorem mem_hardVars_iff {m : ℕ} {v : Fin (pitfallNumVars m)} :
    v ∈ hardVars m ↔ v.1 < hardCount m := by
  simp [hardVars]

/-- Cardinality of `hardVars m` is `hardCount m`. -/
theorem card_hardVars (m : ℕ) : (hardVars m).card = hardCount m := by
  have heq : hardVars m = Finset.univ.image (hardIdxVar m) := by
    ext v
    simp only [mem_hardVars_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      exact ⟨⟨v.1, hv⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [heq, Finset.card_image_of_injective _ (hardIdxVar_injective m), Finset.card_fin]

/-- Membership in `pitfallVars m`. -/
theorem mem_pitfallVars_iff {m : ℕ} {v : Fin (pitfallNumVars m)} :
    v ∈ pitfallVars m ↔ ∃ j : Fin (hardCount m), pitfallVar m j = v := by
  simp [pitfallVars]

/-- Cardinality of `pitfallVars m` is `hardCount m`. -/
theorem card_pitfallVars (m : ℕ) : (pitfallVars m).card = hardCount m := by
  rw [pitfallVars, Finset.card_image_of_injective _ (pitfallVar_injective m), Finset.card_fin]

/-! ### Formula clauses -/

/-- Binary pitfall implication clause `U_{j,i} = (p_j ∨ ¬x_i)`. -/
def pitfallUnitClause (m : ℕ) (j i : Fin (hardCount m)) : Clause (Fin (pitfallNumVars m)) :=
  [(pitfallVar m j, true), (hardIdxVar m i, false)]

/-- Wide pitfall conflict clause `W_j = (p_j ∨ x_0 ∨ ... ∨ x_{M-1})`. -/
def pitfallBigClause (m : ℕ) (j : Fin (hardCount m)) : Clause (Fin (pitfallNumVars m)) :=
  (pitfallVar m j, true) ::
    (List.finRange (hardCount m)).map fun i => (hardIdxVar m i, true)

/-- All binary pitfall implication clauses `U_{j,i}` across all triggers `j` and hard indices `i`.
-/
def pitfallUnitClauses (m : ℕ) : CNF (Fin (pitfallNumVars m)) :=
  (List.finRange (hardCount m)).flatMap fun j =>
    (List.finRange (hardCount m)).map (pitfallUnitClause m j)

/-- All wide pitfall conflict clauses `W_j` across all triggers `j`. -/
def pitfallBigClauses (m : ℕ) : CNF (Fin (pitfallNumVars m)) :=
  (List.finRange (hardCount m)).map (pitfallBigClause m)

/-- Complete pitfall gadget `P_m = all U_{j,i} ++ all W_j`. -/
def pitfallClauses (m : ℕ) : CNF (Fin (pitfallNumVars m)) :=
  pitfallUnitClauses m ++ pitfallBigClauses m

/-- Hard core `H_m`: canonical pigeonhole formula `PHP_{m+1}^m` embedded on `hardVars m`. -/
def hardClauses (m : ℕ) : CNF (Fin (pitfallNumVars m)) :=
  (CNF.pigeonhole (m + 1) m).relabel (hardVar m)

/-- Easy block positive clause `A_i^+ = (s_i ∨ a_i)`. -/
def easyClausePos (m : ℕ) (i : Fin m) : Clause (Fin (pitfallNumVars m)) :=
  [(easySelVar m i, true), (easyAuxVar m i, true)]

/-- Easy block negative clause `A_i^- = (s_i ∨ ¬a_i)`. -/
def easyClauseNeg (m : ℕ) (i : Fin m) : Clause (Fin (pitfallNumVars m)) :=
  [(easySelVar m i, true), (easyAuxVar m i, false)]

/-- Easy top selector clause `D = (¬s_0 ∨ ... ∨ ¬s_{m-1})`. -/
def easyTopClause (m : ℕ) : Clause (Fin (pitfallNumVars m)) :=
  (List.finRange m).map fun i => (easySelVar m i, false)

/-- Complete easy component `E_m` of `2 * m + 1` clauses. -/
def easyClauses (m : ℕ) : CNF (Fin (pitfallNumVars m)) :=
  easyTopClause m ::
    (List.finRange m).flatMap fun i => [easyClausePos m i, easyClauseNeg m i]

/-- **Pitfall formula `F_m = P_m ++ H_m ++ E_m`**:
has `N = 2 * m * (m + 1) + 2 * m` variables, `O(m ^ 4)` clauses, a linear-size `4 * m + 1`
resolution refutation via `E_m`, and hard core `H_m = PHP_{m+1}^m` requiring `2 ^ (m / 24)`
resolution steps whenever any single `easyClausePos m i₀` is omitted. -/
def pitfallFormula (m : ℕ) : CNF (Fin (pitfallNumVars m)) :=
  pitfallClauses m ++ hardClauses m ++ easyClauses m

/-! ### Clause-count and membership helpers -/

/-- Polynomial upper bound on the number of clauses in `pitfallFormula m`. -/
theorem pitfallFormula_length_le (m : ℕ) :
    (pitfallFormula m).length ≤ m ^ 4 + 3 * m ^ 3 + 4 * m ^ 2 + 5 * m + 2 := by
  have hp1 : (pitfallUnitClauses m).length = hardCount m * hardCount m := by
    simp [pitfallUnitClauses, List.length_flatMap]
  have hp2 : (pitfallBigClauses m).length = hardCount m := by
    simp [pitfallBigClauses]
  have hh : (hardClauses m).length ≤ (m + 1) + m * (m + 1) ^ 2 := by
    simpa [hardClauses, CNF.relabel] using CNF.length_pigeonhole_le (m + 1) m
  have he : (easyClauses m).length = 2 * m + 1 := by
    simp only [easyClauses, List.length_cons, List.length_flatMap, List.length_cons,
      List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
    omega
  have htot : (pitfallFormula m).length =
      (pitfallUnitClauses m).length + (pitfallBigClauses m).length +
        (hardClauses m).length + (easyClauses m).length := by
    simp [pitfallFormula, pitfallClauses, List.length_append]
    omega
  calc
    (pitfallFormula m).length
      = hardCount m * hardCount m + hardCount m + (hardClauses m).length + (2 * m + 1) := by
        rw [htot, hp1, hp2, he]
    _ ≤ hardCount m * hardCount m + hardCount m + ((m + 1) + m * (m + 1) ^ 2) + (2 * m + 1) := by
        omega
    _ = m ^ 4 + 3 * m ^ 3 + 4 * m ^ 2 + 5 * m + 2 := by
        unfold hardCount
        ring

/-- Membership characterization for `pitfallFormula m`. -/
theorem mem_pitfallFormula_iff {m : ℕ} {c : Clause (Fin (pitfallNumVars m))} :
    c ∈ pitfallFormula m ↔
      c ∈ pitfallUnitClauses m ∨ c ∈ pitfallBigClauses m ∨
        c ∈ hardClauses m ∨ c ∈ easyClauses m := by
  simp only [pitfallFormula, pitfallClauses, List.mem_append]
  tauto

/-- `pitfallFormula m` equals the concatenation of pitfall unit, pitfall big, hard, and easy
clauses. -/
theorem pitfallFormula_eq_append (m : ℕ) :
    pitfallFormula m =
      pitfallUnitClauses m ++ pitfallBigClauses m ++ hardClauses m ++ easyClauses m := by
  rfl

/-- Equation for `pitfallUnitClause m j i`. -/
theorem pitfallUnitClause_eq (m : ℕ) (j i : Fin (hardCount m)) :
    pitfallUnitClause m j i = [(pitfallVar m j, true), (hardIdxVar m i, false)] := by
  rfl

/-- Equation for `easyClausePos m i`. -/
theorem easyClausePos_eq (m : ℕ) (i : Fin m) :
    easyClausePos m i = [(easySelVar m i, true), (easyAuxVar m i, true)] := by
  rfl

/-- Equation for `easyClauseNeg m i`. -/
theorem easyClauseNeg_eq (m : ℕ) (i : Fin m) :
    easyClauseNeg m i = [(easySelVar m i, true), (easyAuxVar m i, false)] := by
  rfl

/-- Equation for `easyClauses m`. -/
theorem easyClauses_eq (m : ℕ) :
    easyClauses m = easyTopClause m ::
      (List.finRange m).flatMap (fun i => [easyClausePos m i, easyClauseNeg m i]) := by
  rfl

/-- Literal membership in `pitfallUnitClause m j i`. -/
theorem mem_pitfallUnitClause {m : ℕ} {j i : Fin (hardCount m)}
    {l : Literal (Fin (pitfallNumVars m))} :
    l ∈ pitfallUnitClause m j i ↔ l = (pitfallVar m j, true) ∨ l = (hardIdxVar m i, false) := by
  simp [pitfallUnitClause]

/-- Literal membership in `pitfallBigClause m j`. -/
theorem mem_pitfallBigClause {m : ℕ} {j : Fin (hardCount m)}
    {l : Literal (Fin (pitfallNumVars m))} :
    l ∈ pitfallBigClause m j ↔
      l = (pitfallVar m j, true) ∨ ∃ i : Fin (hardCount m), l = (hardIdxVar m i, true) := by
  simp [pitfallBigClause, eq_comm]

/-- Literal membership in `easyClausePos m i`. -/
theorem mem_easyClausePos {m : ℕ} {i : Fin m} {l : Literal (Fin (pitfallNumVars m))} :
    l ∈ easyClausePos m i ↔ l = (easySelVar m i, true) ∨ l = (easyAuxVar m i, true) := by
  simp [easyClausePos]

/-- Literal membership in `easyClauseNeg m i`. -/
theorem mem_easyClauseNeg {m : ℕ} {i : Fin m} {l : Literal (Fin (pitfallNumVars m))} :
    l ∈ easyClauseNeg m i ↔ l = (easySelVar m i, true) ∨ l = (easyAuxVar m i, false) := by
  simp [easyClauseNeg]

/-- Literal membership in `easyTopClause m`. -/
theorem mem_easyTopClause {m : ℕ} {l : Literal (Fin (pitfallNumVars m))} :
    l ∈ easyTopClause m ↔ ∃ i : Fin m, l = (easySelVar m i, false) := by
  simp [easyTopClause, eq_comm]

/-- Membership characterization for `pitfallUnitClauses m`. -/
theorem mem_pitfallUnitClauses {m : ℕ} {c : Clause (Fin (pitfallNumVars m))} :
    c ∈ pitfallUnitClauses m ↔ ∃ j i : Fin (hardCount m), c = pitfallUnitClause m j i := by
  simp [pitfallUnitClauses, eq_comm]

/-- Membership characterization for `pitfallBigClauses m`. -/
theorem mem_pitfallBigClauses {m : ℕ} {c : Clause (Fin (pitfallNumVars m))} :
    c ∈ pitfallBigClauses m ↔ ∃ j : Fin (hardCount m), c = pitfallBigClause m j := by
  simp [pitfallBigClauses, eq_comm]

/-- Membership characterization for `easyClauses m`. -/
theorem mem_easyClauses {m : ℕ} {c : Clause (Fin (pitfallNumVars m))} :
    c ∈ easyClauses m ↔
      c = easyTopClause m ∨ ∃ i : Fin m, c = easyClausePos m i ∨ c = easyClauseNeg m i := by
  simp [easyClauses]

/-- Every literal of every clause in `hardClauses m` has its variable in `hardVars m`. -/
theorem hardClauses_vars_mem_hardVars {m : ℕ} {c : Clause (Fin (pitfallNumVars m))}
    (hc : c ∈ hardClauses m) {l : Literal (Fin (pitfallNumVars m))} (hl : l ∈ c) :
    l.1 ∈ hardVars m := by
  rcases List.mem_map.mp hc with ⟨c₀, _, rfl⟩
  rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
  exact mem_hardVars_iff.mpr (hardVar_val_lt m l₀.1)

/-- Every clause of `hardClauses m` is either an all-positive pigeon clause of length `m` or an
all-negative hole clause of length `2` on two distinct variables. -/
theorem hardClauses_structure {m : ℕ} {c : Clause (Fin (pitfallNumVars m))}
    (hc : c ∈ hardClauses m) :
    (c.length = m ∧ c.Nodup ∧ ∀ l ∈ c, l.2 = true) ∨
      (∃ u v : Fin (pitfallNumVars m), u ≠ v ∧ c = [(u, false), (v, false)]) := by
  rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
  rcases CNF.mem_pigeonhole.mp hc₀ with ⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · simp [Clause.relabel, CNF.pigeonClause]
    · simp only [Clause.relabel, CNF.pigeonClause, List.map_map]
      refine List.Nodup.map ?_ (List.nodup_finRange m)
      intro a b hab
      have := congrArg Prod.fst hab
      exact (Prod.mk.inj (hardVar_injective m this)).2
    · intro l hl
      rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
      rcases List.mem_map.mp hl₀ with ⟨h, _, rfl⟩
      rfl
  · right
    refine ⟨hardVar m (i, j), hardVar m (i', j), ?_, ?_⟩
    · intro heq
      have hpair := Prod.mk.inj (hardVar_injective m heq)
      exact ne_of_lt hne hpair.1
    · simp [Clause.relabel, CNF.holeClause]

/-- `hardClauses m` is unsatisfiable. -/
theorem hardClauses_not_satisfiable (m : ℕ) : ¬ (hardClauses m).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [hardClauses, CNF.eval_relabel] at hσ
  exact CNF.not_satisfiable_pigeonhole (Nat.lt_succ_self m) ⟨σ ∘ hardVar m, hσ⟩

/-! ### Polynomial-size resolution refutation of `pitfallFormula m` -/

/-- Auxiliary resolution proof deriving the double-unit clauses
`[(easySelVar m i, true), (easySelVar m i, true)]` for `i.1 < r` in `3 * r` lines. -/
private theorem easy_units_double_proof (m : ℕ) (r : ℕ) (hr : r ≤ m) :
    ∃ ls : List (Clause (Fin (pitfallNumVars m))),
      (pitfallFormula m).IsProof ls ∧
      ls.length = 3 * r ∧
      ∀ i : Fin m, i.1 < r → [(easySelVar m i, true), (easySelVar m i, true)] ∈ ls := by
  induction r with
  | zero => exact ⟨[], CNF.IsProof.nil, rfl, fun _ hi => by omega⟩
  | succ r ih =>
    obtain ⟨ls, hproof, hlen, hmem⟩ := ih (by omega)
    let i₀ : Fin m := ⟨r, hr⟩
    have hpos_mem : easyClausePos m i₀ ∈ pitfallFormula m := by
      unfold pitfallFormula
      exact List.mem_append_right _ (mem_easyClauses.mpr (Or.inr ⟨i₀, Or.inl rfl⟩))
    have hneg_mem : easyClauseNeg m i₀ ∈ pitfallFormula m := by
      unfold pitfallFormula
      exact List.mem_append_right _ (mem_easyClauses.mpr (Or.inr ⟨i₀, Or.inr rfl⟩))
    have hp1 : (pitfallFormula m).IsProof (easyClausePos m i₀ :: ls) :=
      CNF.IsProof.mem hproof hpos_mem
    have hp2 : (pitfallFormula m).IsProof (easyClauseNeg m i₀ :: easyClausePos m i₀ :: ls) :=
      CNF.IsProof.mem hp1 hneg_mem
    have hne : easySelVar m i₀ ≠ easyAuxVar m i₀ := by
      intro h
      have := congrArg Fin.val h
      simp only [easySelVar, easyAuxVar] at this
      have := i₀.2
      omega
    have hres_eq : (easyClausePos m i₀).resolvent (easyClauseNeg m i₀) (easyAuxVar m i₀) =
        [(easySelVar m i₀, true), (easySelVar m i₀, true)] := by
      simp [Clause.resolvent, easyClausePos, easyClauseNeg, hne]
    have hp3 : (pitfallFormula m).IsProof
        ([(easySelVar m i₀, true), (easySelVar m i₀, true)] ::
          easyClauseNeg m i₀ :: easyClausePos m i₀ :: ls) := by
      rw [← hres_eq]
      refine CNF.IsProof.resolvent (easyAuxVar m i₀) hp2
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self ?_ ?_
      · simp [easyClausePos]
      · simp [easyClauseNeg]
    refine ⟨_, hp3, by simp [hlen]; omega, fun i hi => ?_⟩
    by_cases hir : i.1 < r
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem i hir)))
    · have hieq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
      subst hieq
      exact List.mem_cons_self

/-- **Polynomial-size Resolution refutation of `pitfallFormula m`** (`main.tex:234-236`):
every pitfall formula `pitfallFormula m` has a resolution refutation of linear size `4 * m + 1`. -/
theorem pitfallFormula_refutableInSize (m : ℕ) :
    (pitfallFormula m).RefutableInSize (4 * m + 1) := by
  obtain ⟨ls₀, hproof₀, hlen₀, hunits⟩ := easy_units_double_proof m m le_rfl
  have htop_mem : easyTopClause m ∈ pitfallFormula m := by
    unfold pitfallFormula
    exact List.mem_append_right _ (mem_easyClauses.mpr (Or.inl rfl))
  have hstep : ∀ k (hk : k ≤ m),
      ∃ ls : List (Clause (Fin (pitfallNumVars m))),
        (pitfallFormula m).IsProof ls ∧
        ls.length = 3 * m + 1 + k ∧
        ((List.finRange m).drop k).map (fun i => (easySelVar m i, false)) ∈ ls ∧
        ∀ i : Fin m, [(easySelVar m i, true), (easySelVar m i, true)] ∈ ls := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨easyTopClause m :: ls₀, CNF.IsProof.mem hproof₀ htop_mem, by simp [hlen₀],
        by simp [easyTopClause],
        fun i => List.mem_cons_of_mem _ (hunits i i.2)⟩
    | succ k ih =>
      obtain ⟨ls, hproof, hlen, hdrop, hu⟩ := ih (by omega)
      let i₀ : Fin m := ⟨k, hk⟩
      have hdrop_eq : (List.finRange m).drop k = i₀ :: (List.finRange m).drop (k + 1) := by
        have hklt : k < (List.finRange m).length := by rw [List.length_finRange]; omega
        rw [List.drop_eq_getElem_cons hklt]
        simp [i₀]
      have hcur_mem :
          ((easySelVar m i₀, false) ::
            ((List.finRange m).drop (k + 1)).map (fun i => (easySelVar m i, false))) ∈ ls := by
        simpa [hdrop_eq] using hdrop
      have hres_eq :
          Clause.resolvent [(easySelVar m i₀, true), (easySelVar m i₀, true)]
            ((easySelVar m i₀, false) ::
              ((List.finRange m).drop (k + 1)).map (fun i => (easySelVar m i, false)))
            (easySelVar m i₀) =
          ((List.finRange m).drop (k + 1)).map (fun i => (easySelVar m i, false)) := by
        simp only [Clause.resolvent, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.nil_append]
        rw [List.filter_eq_self]
        intro l hl
        rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
        have hjlt : k + 1 ≤ j.1 := by
          rcases List.mem_iff_getElem.mp hj with ⟨t, ht, rfl⟩
          rw [List.getElem_drop]
          simp only [List.getElem_finRange, Fin.val_cast]
          omega
        simp only [decide_eq_true_eq, ne_eq, Prod.mk.injEq, and_true]
        intro heq
        have := congrArg Fin.val (easySelVar_injective m heq)
        simp only [i₀] at this
        omega
      have hp' : (pitfallFormula m).IsProof
          ((((List.finRange m).drop (k + 1)).map (fun i => (easySelVar m i, false))) :: ls) := by
        rw [← hres_eq]
        exact CNF.IsProof.resolvent (easySelVar m i₀) hproof (hu i₀) hcur_mem
          List.mem_cons_self List.mem_cons_self
      exact ⟨_, hp', by simp [hlen]; omega, List.mem_cons_self,
        fun i => List.mem_cons_of_mem _ (hu i)⟩
  obtain ⟨ls, hproof, hlen, hnil, _⟩ := hstep m le_rfl
  have hdropm : (List.finRange m).drop m = [] := List.drop_eq_nil_of_le (by simp)
  rw [hdropm, List.map_nil] at hnil
  exact ⟨ls, hproof, hnil, by omega⟩

/-- `pitfallFormula m` is unsatisfiable. -/
theorem pitfallFormula_not_satisfiable (m : ℕ) : ¬ (pitfallFormula m).Satisfiable :=
  CNF.exists_refutableInSize_iff_not_satisfiable.mp ⟨4 * m + 1, pitfallFormula_refutableInSize m⟩

/-! ### Exponential Resolution lower bound when any easy clause is omitted -/

/-- **Hard-core isolation lower bound**: any subformula `ψ ⊆ pitfallFormula m` that omits even a
single easy clause `easyClausePos m i₀` requires resolution refutation size at least
`2 ^ (m / 24)`. -/
theorem pitfallFormula_omit_easy_refutable_ge {m : ℕ} {ψ : CNF (Fin (pitfallNumVars m))}
    (hsub : ∀ c ∈ ψ, c ∈ pitfallFormula m) {i₀ : Fin m} (homit : easyClausePos m i₀ ∉ ψ)
    {s : ℕ} (href : ψ.RefutableInSize s) :
    2 ^ (m / 24) ≤ s := by
  let ρ : Fin (pitfallNumVars m) → Option Bool := fun v =>
    if v.1 < hardCount m then none
    else if v.1 < 2 * hardCount m then some true
    else if v = easySelVar m i₀ then some false
    else if v.1 < 2 * hardCount m + m then some true
    else some false
  have hρ_hard : ∀ p : Fin (m + 1) × Fin m, ρ (hardVar m p) = none := fun p => by
    simp [ρ, hardVar_val_lt m p]
  have hρ_pitfall : ∀ j : Fin (hardCount m), ρ (pitfallVar m j) = some true := fun j => by
    have hb := pitfallVar_val_bounds m j
    have h1 : ¬ (pitfallVar m j).1 < hardCount m := by omega
    simp [ρ, h1, hb.2]
  have hρ_sel_eq : ρ (easySelVar m i₀) = some false := by
    have hb := easySelVar_val_bounds m i₀
    have h1 : ¬ (easySelVar m i₀).1 < hardCount m := by omega
    have h2 : ¬ (easySelVar m i₀).1 < 2 * hardCount m := by omega
    simp [ρ, h1, h2]
  have hρ_sel_ne : ∀ i : Fin m, i ≠ i₀ → ρ (easySelVar m i) = some true := fun i hne => by
    have hb := easySelVar_val_bounds m i
    have h1 : ¬ (easySelVar m i).1 < hardCount m := by omega
    have h2 : ¬ (easySelVar m i).1 < 2 * hardCount m := by omega
    have h3 : easySelVar m i ≠ easySelVar m i₀ := fun h => hne (easySelVar_injective m h)
    simp [ρ, h1, h2, h3, hb.2]
  have hρ_aux : ∀ i : Fin m, ρ (easyAuxVar m i) = some false := fun i => by
    have hb := easyAuxVar_val_bounds m i
    have h1 : ¬ (easyAuxVar m i).1 < hardCount m := by omega
    have h2 : ¬ (easyAuxVar m i).1 < 2 * hardCount m := by omega
    have h3 : easyAuxVar m i ≠ easySelVar m i₀ := by
      intro h
      have := congrArg Fin.val h
      have hb0 := easySelVar_val_bounds m i₀
      omega
    have h4 : ¬ (easyAuxVar m i).1 < 2 * hardCount m + m := by omega
    simp [ρ, h1, h2, h3, h4]
  have hrest_sub : ∀ c ∈ ψ.restrictBy ρ, c ∈ hardClauses m := by
    intro c hc
    rcases CNF.mem_restrictBy.mp hc with ⟨d, hdψ, hnsat, rfl⟩
    have hd := hsub d hdψ
    unfold pitfallFormula pitfallClauses at hd
    rcases List.mem_append.mp hd with hd1 | hde
    · rcases List.mem_append.mp hd1 with hdp | hdh
      · rcases List.mem_append.mp hdp with hdu | hdb
        · rcases mem_pitfallUnitClauses.mp hdu with ⟨j, i, rfl⟩
          exact absurd (hρ_pitfall j) (hnsat (pitfallVar m j, true) List.mem_cons_self)
        · rcases mem_pitfallBigClauses.mp hdb with ⟨j, rfl⟩
          exact absurd (hρ_pitfall j) (hnsat (pitfallVar m j, true) List.mem_cons_self)
      · have hfilt : d.filter (fun l => decide (ρ l.1 = none)) = d := by
          rw [List.filter_eq_self]
          intro l hl
          have hlt := mem_hardVars_iff.mp (hardClauses_vars_mem_hardVars hdh hl)
          simp [ρ, hlt]
        rwa [hfilt]
    · rcases mem_easyClauses.mp hde with rfl | ⟨i, rfl | rfl⟩
      · have hmem : (easySelVar m i₀, false) ∈ easyTopClause m :=
          List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩
        exact absurd hρ_sel_eq (hnsat _ hmem)
      · by_cases hi : i = i₀
        · subst hi
          exact absurd hdψ homit
        · exact absurd (hρ_sel_ne i hi) (hnsat (easySelVar m i, true) List.mem_cons_self)
      · exact absurd (hρ_aux i)
          (hnsat (easyAuxVar m i, false) (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases href with ⟨ls, hproof, hnil, hlen⟩
  obtain ⟨ls', hproof', hsub', ks, hks_sub, _, hks_len⟩ := hproof.restrictBy ρ
  have hnil' : [] ∈ ls' := by
    rcases hsub' [] hnil (by simp) with ⟨c', hc', hce⟩
    have hc'nil : c' = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun x hx => List.not_mem_nil (hce x hx))
    rwa [← hc'nil]
  have hlen' : ls'.length ≤ s :=
    le_trans hks_len.length_eq.le (le_trans hks_sub.length_le hlen)
  have hhard_ref : (hardClauses m).RefutableInSize s :=
    ⟨ls', hproof'.mono hrest_sub, hnil', hlen'⟩
  have hphp_ref : (CNF.pigeonhole (m + 1) m).RefutableInSize s :=
    hhard_ref.of_relabel (hardVar_injective m)
  exact CNF.two_pow_le_of_refutableInSize_pigeonhole hphp_ref

end Papers.arxiv_2404_03753
