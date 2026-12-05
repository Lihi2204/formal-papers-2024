module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith

/-!
# Source NP-Hard Problems for IDM Reductions

Derives polynomial-time NP-hardness (directly from `CslibFrontier` NP-complete problems) for
three combinatorial source problems used in our IDM hardness reductions:

1. **`ThreeSatThreeReg`** (Tovey's exact 3-regular 3-SAT-3, `tcs_idm.tex:650-655`):
   clauses of size 2 or 3 with distinct variables, every variable `< numVars` occurring
   exactly 3 times with `≥ 1` positive and `≥ 1` negative occurrence. Reduced in polynomial
   time from `Cslib.Complexity.ExactThreeSAT` via `(φ ++ φ).toThreeOccurrence`.
2. **`EqualCardPartition`** (`tcs_idm.tex:750-755`):
   positive integer lists of even length `≥ 2` admitting a partition into two equal-size
   sub-multisets of equal sum. Reduced from `Cslib.Complexity.Partition`.
3. **`SourcedDirHamPath`** (`tcs_idm.tex:1354-1359`):
   loopless directed graphs on `{0, …, n - 1}` (`n ≥ 1`) with a Hamiltonian path starting at
   `0`. Reduced from `Cslib.Complexity.DirHamPath`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Exact 3-Regular 3-SAT-3 (`ThreeSatThreeReg`) -/

/-- A CNF formula together with its explicit variable count `numVars` (variables `0, …, n - 1`). -/
@[ext]
structure CNF3Reg where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- List of clauses (each a list of `(var, polarity)` literals). -/
  clauses : CNF ℕ
  deriving DecidableEq, Repr

/-- Standard encoding of `CNF3Reg` (`numVars` in unary, `clauses` via `encCNF`). -/
enc_structure encCNF3Reg : CNF3Reg where
  numVars : encUnary, clauses : encCNF

namespace CNF3Reg

/-- Number of positive occurrences of variable `v` in `φ`. -/
@[expose] def posCount (φ : CNF ℕ) (v : ℕ) : ℕ :=
  (φ.flatten.filter fun l => l == (v, true)).length

/-- Number of negative occurrences of variable `v` in `φ`. -/
@[expose] def negCount (φ : CNF ℕ) (v : ℕ) : ℕ :=
  (φ.flatten.filter fun l => l == (v, false)).length

/-- Exact 3-regularity as stated in `tcs_idm.tex:650-655`: nonempty clause list, `numVars ≥ 1`,
every clause has 2 or 3 literals on pairwise distinct variables `< numVars`, and every variable
`< numVars` occurs 3 times total with at least 1 positive and at least 1 negative occurrence. -/
@[expose] def IsValid (Φ : CNF3Reg) : Prop :=
  Φ.clauses ≠ [] ∧ 1 ≤ Φ.numVars ∧
    (∀ c ∈ Φ.clauses, (c.length = 2 ∨ c.length = 3) ∧
      (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 < Φ.numVars) ∧
    (∀ v < Φ.numVars,
      posCount Φ.clauses v + negCount Φ.clauses v = 3 ∧
        1 ≤ posCount Φ.clauses v ∧ 1 ≤ negCount Φ.clauses v)

theorem posCount_eq (φ : CNF ℕ) (v : ℕ) :
    posCount φ v = (φ.flatten.filter fun l => l == (v, true)).length := rfl

theorem negCount_eq (φ : CNF ℕ) (v : ℕ) :
    negCount φ v = (φ.flatten.filter fun l => l == (v, false)).length := rfl

theorem IsValid_eq (Φ : CNF3Reg) :
    Φ.IsValid = (Φ.clauses ≠ [] ∧ 1 ≤ Φ.numVars ∧
      (∀ c ∈ Φ.clauses, (c.length = 2 ∨ c.length = 3) ∧
        (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 < Φ.numVars) ∧
      (∀ v < Φ.numVars,
        posCount Φ.clauses v + negCount Φ.clauses v = 3 ∧
          1 ≤ posCount Φ.clauses v ∧ 1 ≤ negCount Φ.clauses v)) := rfl

/-- Concrete satisfiable 3-regular witness on 2 variables and 3 binary clauses. -/
@[expose] def satWitness : CNF3Reg :=
  ⟨2, [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)]]⟩

/-- Concrete unsatisfiable 3-regular witness on 4 variables and 6 binary clauses. -/
@[expose] def unsatWitness : CNF3Reg :=
  ⟨4, [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (2, true)],
       [(2, false), (3, true)], [(2, false), (3, false)], [(1, true), (3, true)]]⟩

theorem satWitness_isValid : satWitness.IsValid := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro c hc
    simp only [satWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · intro v hv
    dsimp only [satWitness] at hv
    interval_cases v <;> decide

theorem satWitness_satisfiable : satWitness.clauses.Satisfiable := by
  refine ⟨fun _ => true, ?_⟩
  decide

theorem unsatWitness_isValid : unsatWitness.IsValid := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro c hc
    simp only [unsatWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro v hv
    dsimp only [unsatWitness] at hv
    interval_cases v <;> decide

theorem unsatWitness_not_satisfiable : ¬ unsatWitness.clauses.Satisfiable := by
  rintro ⟨σ, hσ⟩
  simp only [unsatWitness, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Literal.eval] at hσ
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
    simp [h0, h1, h2, h3] at hσ

end CNF3Reg

/-- Exact 3-regular 3-SAT-3 decision language. -/
@[expose] def ThreeSatThreeReg : Set CNF3Reg :=
  {Φ | Φ.IsValid ∧ Φ.clauses.Satisfiable}

theorem ThreeSatThreeReg_eq : ThreeSatThreeReg = {Φ | Φ.IsValid ∧ Φ.clauses.Satisfiable} := rfl

private lemma count_filter_implicationPath_false {V : Type*} [DecidableEq V]
    (first current : V) (rest : List V) (x : V) :
    ((CNF.implicationPath first current rest).flatten.filter fun l => l == (x, false)).length =
      (current :: rest).count x := by
  induction rest generalizing current with
  | nil =>
    simp only [CNF.implicationPath, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filter_cons, List.filter_nil, beq_iff_eq, Prod.mk.injEq, and_true, Bool.true_eq_false,
      and_false, ↓reduceIte, List.count_singleton]
    by_cases h : current = x <;> simp [h]
  | cons next rest ih =>
    simp only [CNF.implicationPath, List.flatten_cons, List.filter_append, List.length_append,
      ih next, List.filter_cons, List.filter_nil, beq_iff_eq, Prod.mk.injEq, and_true,
      Bool.true_eq_false, and_false, ↓reduceIte, List.count_cons]
    by_cases h : current = x <;> simp [h, Nat.add_comm]

private lemma count_filter_implicationPath_true {V : Type*} [DecidableEq V]
    (first current : V) (rest : List V) (x : V) :
    ((CNF.implicationPath first current rest).flatten.filter fun l => l == (x, true)).length =
      (rest ++ [first]).count x := by
  induction rest generalizing current with
  | nil =>
    simp only [CNF.implicationPath, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filter_cons, List.filter_nil, beq_iff_eq, Prod.mk.injEq, and_true, Bool.false_eq_true,
      and_false, ↓reduceIte, List.nil_append, List.count_singleton]
    by_cases h : first = x <;> simp [h]
  | cons next rest ih =>
    simp only [CNF.implicationPath, List.flatten_cons]
    rw [List.filter_append, List.length_append, ih next]
    simp only [List.filter_cons, List.filter_nil, beq_iff_eq, Prod.mk.injEq, and_true,
      Bool.false_eq_true, and_false, ↓reduceIte, List.cons_append, List.count_cons]
    by_cases h : next = x <;> simp [h, Nat.add_comm]

private lemma count_filter_implicationCycle {V : Type*} [DecidableEq V]
    (vs : List V) (x : V) (b : Bool) :
    ((CNF.implicationCycle vs).flatten.filter fun l => l == (x, b)).length = vs.count x := by
  cases vs with
  | nil => simp [CNF.implicationCycle]
  | cons first rest =>
    cases b with
    | false => exact count_filter_implicationPath_false first first rest x
    | true =>
      rw [CNF.implicationCycle, count_filter_implicationPath_true]
      rw [List.count_append, List.count_singleton, List.count_cons]

private lemma mem_implicationPath_valid {V : Type*}
    (first current : V) (rest : List V)
    (hnd : (current :: rest).Nodup) (hfn : first ∉ rest) (hne0 : rest = [] → current ≠ first) :
    ∀ c ∈ CNF.implicationPath first current rest,
      c.length = 2 ∧ (c.map Prod.fst).Nodup ∧
        ∀ l ∈ c, l.1 = first ∨ l.1 ∈ current :: rest := by
  induction rest generalizing current with
  | nil =>
    intro c hc
    simp only [CNF.implicationPath, List.mem_singleton] at hc
    subst hc
    refine ⟨rfl, by simp [hne0 rfl], fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · right; exact List.mem_cons_self
    · left; rfl
  | cons next rest ih =>
    intro c hc
    simp only [CNF.implicationPath, List.mem_cons] at hc
    have hcn : current ≠ next := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hnd' : (next :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hfn1 : first ≠ next := fun h => hfn (h ▸ List.mem_cons_self)
    have hfn' : first ∉ rest := fun h => hfn (List.mem_cons_of_mem _ h)
    rcases hc with rfl | htail
    · refine ⟨rfl, by simp [hcn], fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · right; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨hlen, hcnod, hmem⟩ := ih next hnd' hfn' (fun _ => hfn1.symm) c htail
      refine ⟨hlen, hcnod, fun l hl => ?_⟩
      rcases hmem l hl with h1 | h2
      · left; exact h1
      · right; exact List.mem_cons_of_mem _ h2

private lemma mem_implicationCycle_valid {V : Type*} {vs : List V}
    (hnd : vs.Nodup) (hlen : 2 ≤ vs.length) :
    ∀ c ∈ CNF.implicationCycle vs,
      c.length = 2 ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 ∈ vs := by
  cases vs with
  | nil => simp at hlen
  | cons first rest =>
    cases rest with
    | nil => simp at hlen
    | cons second rest' =>
      intro c hc
      have hfn : first ∉ second :: rest' := (List.nodup_cons.mp hnd).1
      obtain ⟨hl, hnod, hmem⟩ :=
        mem_implicationPath_valid first first (second :: rest') hnd hfn (by simp) c hc
      refine ⟨hl, hnod, fun l hlc => ?_⟩
      rcases hmem l hlc with rfl | h2
      · exact List.mem_cons_self
      · exact h2

private lemma mem_fst_of_mem_zipIdx {α : Type*} {l : List α} {a : α} {k n : ℕ}
    (h : (a, k) ∈ l.zipIdx n) : a ∈ l := by
  induction l generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htail)

private lemma nodup_zipIdx_snd {α : Type*} (l : List α) (n : ℕ) :
    ((l.zipIdx n).map Prod.snd).Nodup := by
  have h : (l.zipIdx n).map Prod.snd = List.range' n l.length := by
    induction l generalizing n with
    | nil => simp
    | cons x xs ih => simp [List.zipIdx_cons, List.range'_succ, ih]
  rw [h]
  exact List.nodup_range'

private lemma cnf_vars_append {V : Type*} (φ₁ φ₂ : CNF V) :
    (φ₁ ++ φ₂).vars = φ₁.vars ++ φ₂.vars := by
  simp [CNF.vars]

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have hget : l[l.idxOf l[i]]'hlt = l[i] := List.getElem_idxOf hlt
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

/-- Polynomial-time reduction from `ExactThreeSAT` to `ThreeSatThreeReg`. -/
@[expose] def exactThreeSATToCNF3Reg (φ : CNF ℕ) : CNF3Reg :=
  if φ.isEmpty then CNF3Reg.satWitness
  else if φ.all fun c => decide (c.length = 3) then
    let ψ := φ ++ φ
    let χ := ψ.toThreeOccurrence
    let vs := ψ.occurrenceClauses.vars
    ⟨vs.length, χ.relabel (fun x => vs.idxOf x)⟩
  else CNF3Reg.unsatWitness

private lemma count_lit_relabel_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (χ : CNF V) (vs : List V)
    (hall : ∀ c ∈ χ, ∀ l ∈ c, l.1 ∈ vs)
    (hinj : Set.InjOn f {x | x ∈ vs})
    {x : V} (hx : x ∈ vs) (b : Bool) :
    ((χ.relabel f).flatten.filter fun l => l == (f x, b)).length =
      (χ.flatten.filter fun l => l == (x, b)).length := by
  have hflat : (χ.relabel f).flatten = χ.flatten.map (fun l => (f l.1, l.2)) := by
    induction χ with
    | nil => simp [CNF.relabel]
    | cons c cs ih =>
      rw [CNF.relabel, List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append]
      rw [← CNF.relabel, ih (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))]
      simp [Clause.relabel]
  rw [hflat, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro l hl
  have hl1 : l.1 ∈ vs := by
    obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
    exact hall c hc l hlc
  rcases l with ⟨v, b'⟩
  have hiff : (f v = f x ∧ b' = b) ↔ (v = x ∧ b' = b) :=
    ⟨fun ⟨hf, hb⟩ => ⟨hinj hl1 hx hf, hb⟩, fun ⟨h1, hb⟩ => ⟨h1 ▸ rfl, hb⟩⟩
  apply Bool.eq_iff_iff.mpr
  simpa [Function.comp_def, beq_iff_eq, Prod.mk.injEq] using hiff

private lemma count_lit_flatMap {α V : Type*} [DecidableEq V]
    (l : List α) (g : α → CNF V) (x : V) (b : Bool) :
    ((l.flatMap g).flatten.filter fun p => p == (x, b)).length =
      (l.map fun a => ((g a).flatten.filter fun p => p == (x, b)).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatten_append, List.filter_append, List.length_append, ih]
    simp

private lemma pos_add_neg_eq_var_count {V : Type*} [DecidableEq V] (χ : CNF V) (x : V) :
    (χ.flatten.filter fun l => l == (x, true)).length +
      (χ.flatten.filter fun l => l == (x, false)).length = χ.vars.count x := by
  have hvars : χ.vars = χ.flatten.map Prod.fst := rfl
  rw [hvars]
  induction χ.flatten with
  | nil => simp
  | cons l ls ih =>
    rcases l with ⟨v, b⟩
    cases b <;> by_cases h : v = x <;> simp [h] <;> omega

theorem exactThreeSATToCNF3Reg_isValid (φ : CNF ℕ) : (exactThreeSATToCNF3Reg φ).IsValid := by
  unfold exactThreeSATToCNF3Reg
  split_ifs with hempty hlen3
  · exact CNF3Reg.satWitness_isValid
  · have hne : φ ≠ [] := by simpa using hempty
    have h3 : ∀ c ∈ φ, c.length = 3 := by simpa using hlen3
    set ψ := φ ++ φ
    set χ := ψ.toThreeOccurrence
    set vs := ψ.occurrenceClauses.vars
    have hψne : ψ ≠ [] := by simp [ψ, hne]
    have hψ3 : ∀ c ∈ ψ, c.length = 3 := by
      intro c hc
      rcases List.mem_append.mp hc with h | h <;> exact h3 c h
    have hvs_nd : vs.Nodup := CNF.nodup_vars_occurrenceClauses ψ
    have hvs_ne : 1 ≤ vs.length := by
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil ψ hψne
      have hc3 := hψ3 c hc
      have hvars_ne : ψ.vars ≠ [] := by
        intro hnil
        have hmem : c ≠ [] := by
          intro h; subst h; simp at hc3
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hmem
        have : l.1 ∈ ψ.vars :=
          List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
        simp [hnil] at this
      have hlen_eq : vs.length = ψ.vars.length := by
        simpa [vs] using congrArg List.length (CNF.map_fst_vars_occurrenceClauses ψ)
      have : 0 < ψ.vars.length := List.length_pos_iff.mpr hvars_ne
      omega
    have hχ_mem : ∀ c ∈ χ, (c.length = 2 ∨ c.length = 3) ∧
        (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 ∈ vs := by
      intro c hc
      rw [show χ = ψ.occurrenceClauses ++
        ψ.distinctVars.flatMap
          (fun v => CNF.implicationCycle (ψ.occurrenceCopies v)) from rfl] at hc
      rcases List.mem_append.mp hc with hocc | hcyc
      · simp only [CNF.occurrenceClauses, List.mem_map] at hocc
        rcases hocc with ⟨⟨c₀, i⟩, hci, rfl⟩
        have hc₀ : c₀ ∈ ψ := mem_fst_of_mem_zipIdx hci
        have hclen : c₀.length = 3 := hψ3 c₀ hc₀
        refine ⟨Or.inr (by simp [hclen]), ?_, ?_⟩
        · rw [List.map_map]
          apply List.Nodup.of_map (f := fun x : ℕ × ℕ × ℕ => x.2.2)
          simpa [Function.comp_def] using nodup_zipIdx_snd c₀ 0
        · intro l hl
          simp only [List.mem_map] at hl
          rcases hl with ⟨⟨l₀, j⟩, hlj, rfl⟩
          have hmemC : (c₀.zipIdx.map fun p => ((p.1.1, i, p.2), p.1.2)) ∈
              ψ.occurrenceClauses :=
            List.mem_map.mpr ⟨(c₀, i), hci, rfl⟩
          exact List.mem_map.mpr ⟨((l₀.1, i, j), l₀.2),
            List.mem_flatten.mpr ⟨_, hmemC, List.mem_map.mpr ⟨(l₀, j), hlj, rfl⟩⟩, rfl⟩
      · simp only [List.mem_flatMap] at hcyc
        rcases hcyc with ⟨v, hv, hc_cyc⟩
        have hcopies_nd : (ψ.occurrenceCopies v).Nodup :=
          hvs_nd.filter _
        have hcopies_len : 2 ≤ (ψ.occurrenceCopies v).length := by
          rw [CNF.length_occurrenceCopies]
          have hvφ : v ∈ φ.vars := by
            have hvψ : v ∈ ψ.vars := CNF.mem_distinctVars.mp hv
            rw [show ψ = φ ++ φ from rfl, cnf_vars_append, List.mem_append] at hvψ
            rcases hvψ with h | h <;> exact h
          have hcnt : 1 ≤ φ.vars.count v := List.count_pos_iff.mpr hvφ
          rw [show ψ = φ ++ φ from rfl, cnf_vars_append, List.count_append]
          omega
        obtain ⟨hl2, hnd2, hmem2⟩ := mem_implicationCycle_valid hcopies_nd hcopies_len c hc_cyc
        refine ⟨Or.inl hl2, hnd2, fun l hl => ?_⟩
        have hsub := hmem2 l hl
        simp only [CNF.occurrenceCopies, List.mem_filter] at hsub
        exact hsub.1
    have hinj : Set.InjOn (fun x => vs.idxOf x) {x | x ∈ vs} := by
      intro x hx y hy hxy
      have hgx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
      have hgy := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
      rw [← hgx, ← hgy]
      congr 1
    refine ⟨?_, hvs_ne, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [CNF.relabel, List.length_map, List.length_nil] at hlen
      have hχlen : χ.length = ψ.length + ψ.vars.length :=
        CNF.length_toThreeOccurrence ψ
      have hψpos : 0 < ψ.length := List.length_pos_iff.mpr hψne
      rw [show ψ.toThreeOccurrence.length = χ.length from rfl, hχlen] at hlen
      omega
    · intro c hc
      simp only [CNF.relabel, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩
      obtain ⟨hlen, hnd, hmem⟩ := hχ_mem c₀ hc₀
      refine ⟨by simpa [Clause.relabel] using hlen, ?_, ?_⟩
      · have hmap : (c₀.relabel (fun x => vs.idxOf x)).map Prod.fst =
            (c₀.map Prod.fst).map (fun x => vs.idxOf x) := by
          simp [Clause.relabel, List.map_map, Function.comp_def]
        rw [hmap]
        exact hnd.map_on fun x hx y hy hxy => hinj
          (by obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx; exact hmem l hl)
          (by obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy; exact hmem l hl) hxy
      · intro l hl
        simp only [Clause.relabel, List.mem_map] at hl
        rcases hl with ⟨l₀, hl₀, rfl⟩
        exact List.idxOf_lt_length_iff.mpr (hmem l₀ hl₀)
    · intro v hv
      set x := vs[v]
      have hx : x ∈ vs := List.getElem_mem hv
      have hidx : vs.idxOf x = v := idxOf_getElem_of_nodup hvs_nd v hv
      have hpos : CNF3Reg.posCount (χ.relabel (fun y => vs.idxOf y)) v =
          (χ.flatten.filter fun l => l == (x, true)).length := by
        unfold CNF3Reg.posCount
        rw [← hidx]
        exact count_lit_relabel_of_injOn (fun y => vs.idxOf y) χ vs
          (fun c hc l hl => (hχ_mem c hc).2.2 l hl) hinj hx true
      have hneg : CNF3Reg.negCount (χ.relabel (fun y => vs.idxOf y)) v =
          (χ.flatten.filter fun l => l == (x, false)).length := by
        unfold CNF3Reg.negCount
        rw [← hidx]
        exact count_lit_relabel_of_injOn (fun y => vs.idxOf y) χ vs
          (fun c hc l hl => (hχ_mem c hc).2.2 l hl) hinj hx false
      have htot : (χ.flatten.filter fun l => l == (x, true)).length +
          (χ.flatten.filter fun l => l == (x, false)).length = 3 := by
        rw [pos_add_neg_eq_var_count]
        rw [show χ = ψ.toThreeOccurrence from rfl, CNF.count_vars_toThreeOccurrence]
        have hcnt1 : vs.count x = 1 := List.count_eq_one_of_mem hvs_nd hx
        rw [show ψ.occurrenceClauses.vars = vs from rfl, hcnt1]
      have hcyc_ge (b : Bool) : 1 ≤ (χ.flatten.filter fun l => l == (x, b)).length := by
        rw [show χ = ψ.occurrenceClauses ++
          ψ.distinctVars.flatMap (fun u => CNF.implicationCycle (ψ.occurrenceCopies u)) from rfl]
        rw [List.flatten_append, List.filter_append, List.length_append]
        have hcyc_sum := count_lit_flatMap ψ.distinctVars
          (fun u => CNF.implicationCycle (ψ.occurrenceCopies u)) x b
        have hmem_d : x.1 ∈ ψ.distinctVars := by
          rw [CNF.mem_distinctVars, ← CNF.map_fst_vars_occurrenceClauses]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        have hsingle : 1 ≤ ((CNF.implicationCycle (ψ.occurrenceCopies x.1)).flatten.filter
            fun l => l == (x, b)).length := by
          rw [count_filter_implicationCycle]
          apply List.count_pos_iff.mpr
          rw [CNF.occurrenceCopies, List.mem_filter]
          exact ⟨hx, by simp⟩
        have hle_sum : ((CNF.implicationCycle (ψ.occurrenceCopies x.1)).flatten.filter
            fun l => l == (x, b)).length ≤
            (ψ.distinctVars.map fun u =>
              ((CNF.implicationCycle (ψ.occurrenceCopies u)).flatten.filter
                fun l => l == (x, b)).length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨x.1, hmem_d, rfl⟩)
        omega
      rw [hpos, hneg]
      exact ⟨htot, hcyc_ge true, hcyc_ge false⟩
  · exact CNF3Reg.unsatWitness_isValid

theorem exactThreeSATToCNF3Reg_mem_iff (φ : CNF ℕ) :
    exactThreeSATToCNF3Reg φ ∈ ThreeSatThreeReg ↔ φ ∈ ExactThreeSAT := by
  have hval := exactThreeSATToCNF3Reg_isValid φ
  change (exactThreeSATToCNF3Reg φ).IsValid ∧ (exactThreeSATToCNF3Reg φ).clauses.Satisfiable ↔
    φ ∈ ExactThreeSAT
  simp only [hval, true_and]
  unfold exactThreeSATToCNF3Reg
  split_ifs with hempty hlen3
  · have hnil : φ = [] := by simpa using hempty
    subst hnil
    constructor
    · intro _; exact ⟨by simp, ⟨fun _ => true, by decide⟩⟩
    · intro _; exact CNF3Reg.satWitness_satisfiable
  · have h3 : ∀ c ∈ φ, c.length = 3 := by simpa using hlen3
    set ψ := φ ++ φ
    set χ := ψ.toThreeOccurrence
    set vs := ψ.occurrenceClauses.vars
    have hsat_rel : (χ.relabel (fun x => vs.idxOf x)).Satisfiable ↔ χ.Satisfiable := by
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨σ ∘ fun x => vs.idxOf x, ?_⟩
        rwa [← CNF.eval_relabel]
      · rintro ⟨τ, hτ⟩
        refine ⟨fun i => if hi : i < vs.length then τ vs[i] else false, ?_⟩
        rw [CNF.eval_relabel]
        have hcongr : χ.eval ((fun i => if hi : i < vs.length then τ vs[i] else false) ∘
            fun x => vs.idxOf x) = χ.eval τ := by
          apply CNF.eval_congr
          intro x hx
          have hxv : x ∈ vs := by
            have hcnt : χ.vars.count x = 3 * vs.count x := by
              simpa [χ, vs] using CNF.count_vars_toThreeOccurrence ψ x
            have hpos : 0 < χ.vars.count x := List.count_pos_iff.mpr hx
            exact List.count_pos_iff.mp (by omega)
          have hlt : vs.idxOf x < vs.length := List.idxOf_lt_length_iff.mpr hxv
          simp [hlt]
        rw [hcongr]
        exact hτ
    have hsat_dup : ψ.Satisfiable ↔ φ.Satisfiable := by
      constructor
      · rintro ⟨σ, hσ⟩
        simp only [ψ, CNF.eval_append, Bool.and_eq_true] at hσ
        exact ⟨σ, hσ.1⟩
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, by simp [ψ, CNF.eval_append, hσ]⟩
    rw [hsat_rel, CNF.satisfiable_toThreeOccurrence, hsat_dup]
    exact ⟨fun h => ⟨h3, h⟩, fun h => h.2⟩
  · have hnot3 : ¬ ∀ c ∈ φ, c.length = 3 := by simpa using hlen3
    simp [ExactThreeSAT, hnot3, CNF3Reg.unsatWitness_not_satisfiable]

@[fun_prop]
theorem computableInPolyTime_exactThreeSATToCNF3Reg :
    ComputableInPolyTime exactThreeSATToCNF3Reg encCNF encCNF3Reg := by
  have hbranch : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let ψ := φ ++ φ
        let χ := ψ.toThreeOccurrence
        let vs := ψ.occurrenceClauses.vars
        (⟨vs.length, χ.relabel (fun x => vs.idxOf x)⟩ : CNF3Reg)) encCNF encCNF3Reg := by
    have hψ : ComputableInPolyTime (fun φ : CNF ℕ => φ ++ φ) encCNF encCNF := by fun_prop
    have hχ : ComputableInPolyTime (fun φ : CNF ℕ => (φ ++ φ).toThreeOccurrence)
        encCNF (encCNFOver (encPair encNat (encPair encUnary encUnary))) :=
      (CNF.computableInPolyTime_toThreeOccurrence encNat).comp hψ
    have hvs : ComputableInPolyTime (fun φ : CNF ℕ => (φ ++ φ).occurrenceClauses.vars)
        encCNF (encList (encPair encNat (encPair encUnary encUnary))) := by
      have hocc := (CNF.computableInPolyTime_occurrenceClauses encNat).comp hψ
      fun_prop
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ => (φ ++ φ).occurrenceClauses.vars.length)
        encCNF encUnary := by fun_prop
    have hrel : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          (φ ++ φ).toThreeOccurrence.relabel
            (fun x => (φ ++ φ).occurrenceClauses.vars.idxOf x)) encCNF encCNF := by
      unfold CNF.relabel Clause.relabel
      refine ComputableInPolyTime.mapWithInput hχ ?_
      refine ComputableInPolyTime.mapWithInput (snd _ _) ?_
      refine ComputableInPolyTime.prod ?_ (by fun_prop)
      have hidxU : ComputableInPolyTime
          (fun p : (CNF ℕ × Clause (ℕ × ℕ × ℕ)) × Literal (ℕ × ℕ × ℕ) =>
            ((p.1.1 ++ p.1.1).occurrenceClauses.vars).idxOf p.2.1)
          (encPair (encPair encCNF
              (encClause (encPair encNat (encPair encUnary encUnary))))
            (encPair (encPair encNat (encPair encUnary encUnary)) encBool)) encUnary := by
        fun_prop
      exact unary_to_binary.comp hidxU
    exact encCNF3Reg_mk_polyTime hlen hrel
  unfold exactThreeSATToCNF3Reg
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite (by fun_prop) hbranch (by fun_prop))

theorem threeSatThreeReg_npHard : NPHard encCNF3Reg ThreeSatThreeReg :=
  ExactThreeSAT_npHard.trans
    ⟨exactThreeSATToCNF3Reg, computableInPolyTime_exactThreeSATToCNF3Reg,
      fun φ => (exactThreeSATToCNF3Reg_mem_iff φ).symm⟩

/-! ### 2. Equal Cardinality Partition (`EqualCardPartition`) -/

/-- Sum of entries of `ds` selected by `mask` with polarity `side`. -/
@[expose] def maskedSum : List ℕ → List Bool → Bool → ℕ
  | [], _, _ => 0
  | _, [], _ => 0
  | d :: ds, b :: bs, side => (if b = side then d else 0) + maskedSum ds bs side

theorem maskedSum_nil (ms : List Bool) (side : Bool) : maskedSum [] ms side = 0 := rfl

theorem maskedSum_nil_right (ds : List ℕ) (side : Bool) : maskedSum ds [] side = 0 := by
  cases ds <;> rfl

theorem maskedSum_cons (d : ℕ) (ds : List ℕ) (b : Bool) (bs : List Bool) (side : Bool) :
    maskedSum (d :: ds) (b :: bs) side =
      (if b = side then d else 0) + maskedSum ds bs side := rfl

/-- **Equal Cardinality Partition** (`tcs_idm.tex:750-755`): positive integer lists of even
length `≥ 2` admitting a partition into two equal-sized halves of equal sum. -/
@[expose] def EqualCardPartition : Set (List ℕ) :=
  {ds | 2 ≤ ds.length ∧ ds.length % 2 = 0 ∧ (∀ d ∈ ds, 1 ≤ d) ∧
    ∃ mask : List Bool, mask.length = ds.length ∧
      mask.count true = ds.length / 2 ∧
      maskedSum ds mask true = maskedSum ds mask false}

private lemma maskedSum_append (l₁ l₂ : List ℕ) (m₁ m₂ : List Bool) (side : Bool)
    (h : m₁.length = l₁.length) :
    maskedSum (l₁ ++ l₂) (m₁ ++ m₂) side = maskedSum l₁ m₁ side + maskedSum l₂ m₂ side := by
  induction l₁ generalizing m₁ with
  | nil =>
    cases m₁ with
    | nil => simp [maskedSum]
    | cons _ _ => simp at h
  | cons d ds ih =>
    cases m₁ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.cons_append, maskedSum, List.length_cons] at h ⊢
      rw [ih bs (by omega)]
      omega

private lemma maskedSum_map_add (l : List ℕ) (c : ℕ) (m : List Bool) (side : Bool)
    (h : m.length = l.length) :
    maskedSum (l.map (· + c)) m side = maskedSum l m side + c * m.count side := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp [maskedSum]
    | cons _ _ => simp at h
  | cons d ds ih =>
    cases m with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, maskedSum, List.length_cons, List.count_cons] at h ⊢
      rw [ih bs (by omega)]
      by_cases hb : b = side
      · simp [hb, Nat.mul_add]; omega
      · simp [hb]

private lemma maskedSum_replicate_one (n : ℕ) (m : List Bool) (side : Bool)
    (h : m.length = n) :
    maskedSum (List.replicate n 1) m side = m.count side := by
  induction n generalizing m with
  | zero =>
    cases m with
    | nil => simp [maskedSum]
    | cons _ _ => simp at h
  | succ n ih =>
    cases m with
    | nil => simp at h
    | cons b bs =>
      simp only [List.replicate_succ, maskedSum, List.length_cons, List.count_cons] at h ⊢
      rw [ih bs (by omega)]
      by_cases hb : b = side
      · simp [hb]; omega
      · simp [hb]

private lemma maskedSum_true_add_false (l : List ℕ) (m : List Bool) (h : m.length = l.length) :
    maskedSum l m true + maskedSum l m false = l.sum := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp [maskedSum]
    | cons _ _ => simp at h
  | cons d ds ih =>
    cases m with
    | nil => simp at h
    | cons b bs =>
      simp only [maskedSum, List.sum_cons, List.length_cons] at h ⊢
      have := ih bs (by omega)
      cases b <;> simp <;> omega

private lemma count_true_add_false (m : List Bool) :
    m.count true + m.count false = m.length := by
  induction m with
  | nil => simp
  | cons b bs ih => cases b <;> simp <;> omega

private lemma sublist_iff_exists_mask (l : List ℕ) (P : ℕ → Prop) :
    (∃ s : List ℕ, s.Sublist l ∧ P s.sum) ↔
      ∃ m : List Bool, m.length = l.length ∧ P (maskedSum l m true) := by
  induction l generalizing P with
  | nil =>
    constructor
    · rintro ⟨s, hs, hP⟩
      cases hs
      exact ⟨[], rfl, hP⟩
    · rintro ⟨m, hm, hP⟩
      cases m with
      | nil => exact ⟨[], List.Sublist.slnil, hP⟩
      | cons _ _ => simp at hm
  | cons d ds ih =>
    constructor
    · rintro ⟨s, hs, hP⟩
      cases hs with
      | cons _ hsub =>
        obtain ⟨m, hm, hPm⟩ := (ih P).mp ⟨s, hsub, hP⟩
        exact ⟨false :: m, by simp [hm], by simpa [maskedSum] using hPm⟩
      | cons_cons _ hsub =>
        rename_i s'
        obtain ⟨m, hm, hPm⟩ := (ih (fun x => P (d + x))).mp ⟨s', hsub, by simpa using hP⟩
        exact ⟨true :: m, by simp [hm], by simpa [maskedSum] using hPm⟩
    · rintro ⟨m, hm, hP⟩
      cases m with
      | nil => simp at hm
      | cons b bs =>
        cases b with
        | false =>
          obtain ⟨s, hs, hPs⟩ :=
            (ih P).mpr ⟨bs, by simpa using hm, by simpa [maskedSum] using hP⟩
          exact ⟨s, hs.cons d, hPs⟩
        | true =>
          obtain ⟨s, hs, hPs⟩ :=
            (ih (fun x => P (d + x))).mpr ⟨bs, by simpa using hm, by simpa [maskedSum] using hP⟩
          exact ⟨d :: s, hs.cons_cons d, by simpa using hPs⟩

/-- Polynomial-time reduction from `Partition` to `EqualCardPartition`. -/
@[expose] def partitionToEqualCard (ds : List ℕ) : List ℕ :=
  let ds₀ := ds.filter fun x => decide (x ≠ 0)
  if ds₀.isEmpty then [1, 1]
  else if ds₀.length == 1 then [1, 2]
  else ds₀.map (· + 1) ++ List.replicate ds₀.length 1

private lemma sum_filter_ne_zero (ds : List ℕ) :
    (ds.filter fun x => decide (x ≠ 0)).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha
      rw [show decide ((0 : ℕ) ≠ 0) = false from rfl]
      simpa using ih
    · rw [decide_eq_true ha]
      simp only [↓reduceIte, List.sum_cons, ih]

private lemma filter_ne_zero_mem_partition_iff (ds : List ℕ) :
    (ds.filter fun x => decide (x ≠ 0)) ∈ Partition ↔ ds ∈ Partition := by
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist, sum_filter_ne_zero]
  constructor
  · rintro ⟨s, hs, h2⟩
    exact ⟨s, hs.trans (List.filter_sublist), h2⟩
  · rintro ⟨s, hs, h2⟩
    exact ⟨s.filter fun x => decide (x ≠ 0), hs.filter _, by rw [sum_filter_ne_zero, h2]⟩

theorem partitionToEqualCard_mem_iff (ds : List ℕ) :
    partitionToEqualCard ds ∈ EqualCardPartition ↔ ds ∈ Partition := by
  rw [← filter_ne_zero_mem_partition_iff ds]
  set ds₀ := ds.filter fun x => decide (x ≠ 0)
  have hpos : ∀ d ∈ ds₀, 1 ≤ d := by
    intro d hd
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    omega
  unfold partitionToEqualCard
  change (if ds₀.isEmpty then [1, 1] else if ds₀.length == 1 then [1, 2] else
    ds₀.map (· + 1) ++ List.replicate ds₀.length 1) ∈ EqualCardPartition ↔ ds₀ ∈ Partition
  split_ifs with h0 h1
  · have hnil : ds₀ = [] := by simpa using h0
    rw [hnil]
    constructor
    · intro _; rw [mem_Partition_iff_sublist]; exact ⟨[], List.Sublist.slnil, by simp⟩
    · intro _
      refine ⟨by decide, by decide, by decide, [true, false], by decide, by decide, by decide⟩
  · have hlen1 : ds₀.length = 1 := by simpa using h1
    rcases List.length_eq_one_iff.mp hlen1 with ⟨a, ha⟩
    have ha1 : 1 ≤ a := hpos a (ha ▸ List.mem_cons_self)
    have hnoP : ds₀ ∉ Partition := by
      rw [mem_Partition_iff_sublist, ha]
      rintro ⟨s, hs, h2⟩
      cases hs with
      | cons _ hsub => cases hsub; simp at h2; omega
      | cons_cons _ hsub => cases hsub; simp at h2; omega
    have hnoE : [1, 2] ∉ EqualCardPartition := by
      rintro ⟨_, _, _, m, hml, hct, hmeq⟩
      rcases m with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩
      · simp at hml
      · simp at hml
      · cases b₁ <;> cases b₂ <;> simp [maskedSum] at hct hmeq
      · simp at hml
    simp [hnoP, hnoE]
  · have hge2 : 2 ≤ ds₀.length := by
      have hne : ds₀ ≠ [] := by simpa using h0
      have hne1 : ds₀.length ≠ 1 := by simpa using h1
      have : 0 < ds₀.length := List.length_pos_iff.mpr hne
      omega
    set n := ds₀.length
    set L := ds₀.map (· + 1) ++ List.replicate n 1
    have hLlen : L.length = 2 * n := by simp [L, n]; omega
    rw [mem_Partition_iff_sublist, sublist_iff_exists_mask ds₀ (fun x => 2 * x = ds₀.sum)]
    constructor
    · rintro ⟨_, _, _, mask, hml, hct, hmeq⟩
      have hmaskLen : mask.length = 2 * n := hml.trans hLlen
      have hcf := count_true_add_false mask
      have hct' : mask.count true = n := by omega
      have hcf' : mask.count false = n := by omega
      let m₁ := mask.take n
      let m₂ := mask.drop n
      have hm₁ : m₁.length = n := by simp [m₁, hmaskLen]; omega
      have hsplit : m₁ ++ m₂ = mask := List.take_append_drop n mask
      have hside (side : Bool) :
          maskedSum L mask side = maskedSum ds₀ m₁ side + mask.count side := by
        conv_lhs => rw [← hsplit]
        rw [maskedSum_append (ds₀.map (· + 1)) (List.replicate n 1) m₁ m₂ side (by simpa using hm₁),
          maskedSum_map_add ds₀ 1 m₁ side hm₁,
          maskedSum_replicate_one n m₂ side (by simp [m₂, hmaskLen]; omega)]
        have hcsum : m₁.count side + m₂.count side = mask.count side := by
          rw [← List.count_append, hsplit]
        omega
      rw [hside true, hside false, hct', hcf'] at hmeq
      have htot := maskedSum_true_add_false ds₀ m₁ hm₁
      exact ⟨m₁, hm₁, by omega⟩
    · rintro ⟨m₁, hm₁, h2⟩
      have htot := maskedSum_true_add_false ds₀ m₁ hm₁
      have heq1 : maskedSum ds₀ m₁ true = maskedSum ds₀ m₁ false := by omega
      let k := m₁.count true
      have hkn : k ≤ n := by
        have := count_true_add_false m₁
        dsimp only [k]; omega
      let m₂ := List.replicate (n - k) true ++ List.replicate k false
      let mask := m₁ ++ m₂
      have hm₂ : m₂.length = n := by simp [m₂]; omega
      have hmask_len : mask.length = L.length := by simp [mask, hLlen, hm₁, hm₂]; omega
      have hct : mask.count true = L.length / 2 := by
        simp only [mask, m₂, List.count_append, List.count_replicate, beq_iff_eq, ↓reduceIte,
          Bool.false_eq_true, hLlen]
        dsimp only [k]; omega
      have hcf : mask.count false = n := by
        have := count_true_add_false mask
        omega
      have hside (side : Bool) :
          maskedSum L mask side = maskedSum ds₀ m₁ side + mask.count side := by
        rw [maskedSum_append (ds₀.map (· + 1)) (List.replicate n 1) m₁ m₂ side (by simpa using hm₁),
          maskedSum_map_add ds₀ 1 m₁ side hm₁,
          maskedSum_replicate_one n m₂ side hm₂]
        have hcsum : m₁.count side + m₂.count side = mask.count side := by
          rw [← List.count_append]
        omega
      refine ⟨by omega, by omega, ?_, mask, hmask_len, hct, ?_⟩
      · intro x hx
        simp only [L, List.mem_append, List.mem_map, List.mem_replicate] at hx
        rcases hx with ⟨d, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
      · rw [hside true, hside false, hct, hcf, hLlen]
        omega

@[fun_prop]
theorem computableInPolyTime_partitionToEqualCard :
    ComputableInPolyTime partitionToEqualCard (encList encNat) (encList encNat) := by
  unfold partitionToEqualCard
  fun_prop

theorem equalCardPartition_npHard : NPHard (encList encNat) EqualCardPartition :=
  Partition_npHard.trans
    ⟨partitionToEqualCard, computableInPolyTime_partitionToEqualCard,
      fun ds => (partitionToEqualCard_mem_iff ds).symm⟩

/-! ### 3. Sourced Directed Hamiltonian Path (`SourcedDirHamPath`) -/

/-- A compact loopless directed graph on `{0, …, numNodes - 1}` with source `0`. -/
@[ext]
structure SourcedDigraph where
  /-- Number of vertices `n ≥ 1`. -/
  numNodes : ℕ
  /-- Directed edges `(u, v)` with `u, v < numNodes` and `u ≠ v`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Standard encoding of `SourcedDigraph` (`numNodes` in unary). -/
enc_structure encSourcedDigraph : SourcedDigraph where
  numNodes : encUnary, edges : (encList (encPair encNat encNat))

namespace SourcedDigraph

/-- Well-formedness: `1 ≤ numNodes`, all endpoints `< numNodes`, no self-loops. -/
@[expose] def IsValid (G : SourcedDigraph) : Prop :=
  1 ≤ G.numNodes ∧ ∀ e ∈ G.edges, e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2

theorem IsValid_eq (G : SourcedDigraph) :
    G.IsValid =
      (1 ≤ G.numNodes ∧ ∀ e ∈ G.edges, e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2) := rfl

/-- Existence of a directed Hamiltonian path starting at vertex `0`. -/
@[expose] def HasSourcedHamPath (G : SourcedDigraph) : Prop :=
  ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v < G.numNodes) ∧
    p.head? = some 0 ∧ p.IsChain fun u v => (u, v) ∈ G.edges

end SourcedDigraph

/-- **Sourced Hamiltonian Path** (`tcs_idm.tex:1354-1359`): compact loopless directed graphs
with a Hamiltonian path starting at `0`. -/
@[expose] def SourcedDirHamPath : Set SourcedDigraph :=
  {G | G.IsValid ∧ G.HasSourcedHamPath}

/-- Compacted vertex list for `dirHamPathToSourced`, placing `x.source` at index `0`. -/
@[expose] def sourcedVertexList (x : PathInstance) : List ℕ :=
  x.source ::
    ((x.graph.vertices.eraseDupsBy fun a b => decide (a = b)).filter fun v => decide (v ≠ x.source))

/-- Polynomial-time reduction from `DirHamPath` to `SourcedDirHamPath`: compact declared
vertices with `source` at index `0` and attach a fresh sink vertex `n` reachable only from
`target`. -/
@[expose] def dirHamPathToSourced (x : PathInstance) : SourcedDigraph :=
  if decide (x.source ∈ x.graph.vertices ∧ x.target ∈ x.graph.vertices) then
    let vs := sourcedVertexList x
    let n := vs.length
    let origEdges :=
      (x.graph.edges.filter fun e => decide (e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2)).map
        fun e => (vs.idxOf e.1, vs.idxOf e.2)
    ⟨n + 1, (vs.idxOf x.target, n) :: origEdges⟩
  else
    ⟨2, []⟩

private lemma isChain_map_iff {α β : Type*} (f : α → β) (R : β → β → Prop) (l : List α) :
    (l.map f).IsChain R ↔ l.IsChain (fun a b => R (f a) (f b)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      simp only [List.map_cons, List.isChain_cons_cons]
      exact and_congr Iff.rfl ih

private lemma isChain_dropLast_snoc {α : Type*} {R : α → α → Prop} {l : List α} {a : α}
    (h : (l ++ [a]).IsChain R) :
    l.IsChain R ∧ ∀ b, l.getLast? = some b → R b a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true, List.getLast?_singleton, Option.some.injEq] at h ⊢
      exact ⟨trivial, fun b hb => hb.symm ▸ h⟩
    | cons y l' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      obtain ⟨hch, hlast⟩ := ih h.2
      refine ⟨⟨h.1, hch⟩, fun b hb => ?_⟩
      apply hlast b
      simpa [List.getLast?_cons_cons] using hb

theorem dirHamPathToSourced_isValid (x : PathInstance) :
    (dirHamPathToSourced x).IsValid := by
  unfold dirHamPathToSourced
  split_ifs with hmem
  · set vs := sourcedVertexList x
    have ht_mem : x.target ∈ vs := by
      have ht : x.target ∈ x.graph.vertices := (of_decide_eq_true hmem).2
      by_cases hst : x.target = x.source
      · rw [hst]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr
          ⟨List.mem_eraseDupsBy_eq.mpr ht, decide_eq_true hst⟩)
    have ht_lt : vs.idxOf x.target < vs.length := List.idxOf_lt_length_iff.mpr ht_mem
    refine ⟨Nat.succ_pos _, ?_⟩
    intro e he
    simp only [List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    rcases he with rfl | ⟨e₀, ⟨_, h1, h2, hne⟩, rfl⟩
    · exact ⟨Nat.lt_succ_of_lt ht_lt, Nat.lt_succ_self _, Nat.ne_of_lt ht_lt⟩
    · have hlt1 : vs.idxOf e₀.1 < vs.length := List.idxOf_lt_length_iff.mpr h1
      have hlt2 : vs.idxOf e₀.2 < vs.length := List.idxOf_lt_length_iff.mpr h2
      have hne_idx : vs.idxOf e₀.1 ≠ vs.idxOf e₀.2 := by
        intro heq
        have hg1 := List.getElem_idxOf hlt1
        have hg2 := List.getElem_idxOf hlt2
        exact hne (by rw [← hg1, ← hg2]; congr 1)
      exact ⟨Nat.lt_succ_of_lt hlt1, Nat.lt_succ_of_lt hlt2, hne_idx⟩
  · exact ⟨by decide, fun e he => by cases he⟩

private lemma isChain_imp_of_nodup {α : Type*} {R S : α → α → Prop} {l : List α}
    (hnd : l.Nodup) (hch : l.IsChain R)
    (himp : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      simp only [List.isChain_cons_cons] at hch ⊢
      have hne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      refine ⟨himp a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) hne hch.1,
        ih (List.nodup_cons.mp hnd).2 hch.2 fun x hx y hy =>
          himp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

theorem dirHamPathToSourced_mem_iff (x : PathInstance) :
    dirHamPathToSourced x ∈ SourcedDirHamPath ↔ x ∈ DirHamPath := by
  have hval := dirHamPathToSourced_isValid x
  change (dirHamPathToSourced x).IsValid ∧ (dirHamPathToSourced x).HasSourcedHamPath ↔
    x ∈ DirHamPath
  simp only [hval, true_and]
  unfold dirHamPathToSourced
  split_ifs with hmem
  · obtain ⟨hs_mem, ht_mem⟩ := of_decide_eq_true hmem
    set vs := sourcedVertexList x
    set n := vs.length
    have hvs_mem : ∀ v, v ∈ vs ↔ v ∈ x.graph.vertices := by
      intro v
      simp only [vs, sourcedVertexList, List.mem_cons, List.mem_filter, List.mem_eraseDupsBy_eq,
        decide_eq_true_eq]
      by_cases hvs' : v = x.source
      · subst hvs'; simp [hs_mem]
      · simp [hvs']
    have hvs_nd : vs.Nodup := by
      rw [show vs = sourcedVertexList x from rfl, sourcedVertexList, List.nodup_cons]
      refine ⟨?_, (List.nodup_eraseDupsBy_eq _).filter _⟩
      simp
    have ht_vs : x.target ∈ vs := (hvs_mem x.target).mpr ht_mem
    have ht_lt : vs.idxOf x.target < n := List.idxOf_lt_length_iff.mpr ht_vs
    have hidx_inj : ∀ u ∈ vs, ∀ v ∈ vs, vs.idxOf u = vs.idxOf v → u = v := by
      intro u hu v hv huv
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
      rw [← h1, ← h2]; congr 1
    constructor
    · rintro ⟨p, hp_nd, hp_cov, hp_head, hp_ch⟩
      have hn_mem : n ∈ p := (hp_cov n).mpr (Nat.lt_succ_self n)
      have hno_out : ∀ v, (n, v) ∉ (⟨n + 1, (vs.idxOf x.target, n) ::
          (x.graph.edges.filter fun e => decide (e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2)).map
            fun e => (vs.idxOf e.1, vs.idxOf e.2)⟩ : SourcedDigraph).edges := by
        intro v hv
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hv
        rcases hv with ⟨h1, _⟩ | ⟨e₀, ⟨_, h1, _, _⟩, heq⟩
        · omega
        · have : vs.idxOf e₀.1 < n := List.idxOf_lt_length_iff.mpr h1
          omega
      have hp_last : p.getLast? = some n := by
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hn_mem
        cases l₂ with
        | nil => simp
        | cons b l₂' =>
          have hsub : (n :: b :: l₂').IsChain _ :=
            (List.isChain_append.mp hp_ch).2.1
          exact absurd (List.isChain_cons_cons.mp hsub).1 (hno_out b)
      have hp_ne : p ≠ [] := fun h => by simp [h] at hp_head
      have hp_split : p.dropLast ++ [n] = p := by
        have hgl := List.dropLast_append_getLast hp_ne
        have : p.getLast hp_ne = n := by
          have := List.getLast?_eq_some_getLast hp_ne
          rw [hp_last] at this
          exact Option.some.inj this.symm
        rwa [this] at hgl
      set q := p.dropLast
      have hq_nd : q.Nodup := by
        have : (q ++ [n]).Nodup := hp_split.symm ▸ hp_nd
        exact (List.nodup_append.mp this).1
      have hq_not_n : n ∉ q := by
        have hnd' : (q ++ [n]).Nodup := hp_split.symm ▸ hp_nd
        intro hq
        exact (List.nodup_append.mp hnd').2.2 n hq n List.mem_cons_self rfl
      have hq_cov : ∀ v, v ∈ q ↔ v < n := by
        intro v
        have hmem_p : v ∈ q ∨ v = n ↔ v < n + 1 := by
          simpa [← hp_split, List.mem_append] using hp_cov v
        constructor
        · intro hvq
          have hvlt : v < n + 1 := hmem_p.mp (Or.inl hvq)
          have hvne : v ≠ n := fun h => hq_not_n (h ▸ hvq)
          omega
        · intro hvlt
          rcases hmem_p.mpr (by omega) with h | rfl
          · exact h
          · omega
      have hq_ne : q ≠ [] := by
        intro hnil
        have : 0 ∈ q := (hq_cov 0).mpr (by simp [n, vs, sourcedVertexList])
        simp [hnil] at this
      have hq_head : q.head? = some 0 := by
        rw [← hp_split, List.head?_append_of_ne_nil _ hq_ne] at hp_head
        exact hp_head
      obtain ⟨hq_ch, hq_last_edge⟩ := isChain_dropLast_snoc (hp_split.symm ▸ hp_ch)
      have hq_last : q.getLast? = some (vs.idxOf x.target) := by
        have hlast_some := List.getLast?_eq_some_getLast hq_ne
        have hedge := hq_last_edge (q.getLast hq_ne) hlast_some
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hedge
        rcases hedge with ⟨h1, _⟩ | ⟨e₀, ⟨_, _, h2, _⟩, heq⟩
        · rw [hlast_some, h1]
        · have : vs.idxOf e₀.2 < n := List.idxOf_lt_length_iff.mpr h2
          omega
      refine ⟨q.map (fun i => vs.getD i 0), ?_, ?_, ?_, ?_⟩
      · refine hq_nd.map_on fun i hi j hj hij => ?_
        have hi' : i < n := (hq_cov i).mp hi
        have hj' : j < n := (hq_cov j).mp hj
        simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
        exact (List.Nodup.getElem_inj_iff hvs_nd).mp hij
      · intro v
        rw [← hvs_mem v]
        simp only [List.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi' : i < n := (hq_cov i).mp hi
          rw [List.getD_eq_getElem _ _ hi']
          exact List.getElem_mem hi'
        · intro hv
          refine ⟨vs.idxOf v, (hq_cov _).mpr (List.idxOf_lt_length_iff.mpr hv), ?_⟩
          have hlt : vs.idxOf v < n := List.idxOf_lt_length_iff.mpr hv
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_idxOf hlt
      · cases hq : q with
        | nil => exact absurd hq hq_ne
        | cons a as =>
          rw [hq] at hq_head
          have ha0 : a = 0 := Option.some.inj hq_head
          subst ha0
          simp [vs, sourcedVertexList]
      · refine ⟨?_, ?_⟩
        · rw [List.getLast?_map, hq_last]
          simp only [Option.map_some, Option.some.injEq]
          rw [List.getD_eq_getElem _ _ ht_lt, List.getElem_idxOf ht_lt]
        · rw [isChain_map_iff]
          refine isChain_imp_of_nodup hq_nd hq_ch fun u _ v hv _ huv => ?_
          simp only [List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at huv
          rcases huv with ⟨_, hvn⟩ | ⟨e₀, ⟨he₀, h1, h2, _⟩, rfl, rfl⟩
          · have : n ∈ q := by rwa [show n = vs.length from rfl, ← hvn]
            exact absurd this hq_not_n
          · have h1' : vs.idxOf e₀.1 < n := List.idxOf_lt_length_iff.mpr h1
            have h2' : vs.idxOf e₀.2 < n := List.idxOf_lt_length_iff.mpr h2
            rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2',
              List.getElem_idxOf h1', List.getElem_idxOf h2']
            exact he₀
    · rintro ⟨p, hp_nd, hp_cov, hp_head, hp_last, hp_ch⟩
      let q := p.map (fun v => vs.idxOf v)
      refine ⟨q ++ [n], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hp_nd.map_on fun u hu v hv =>
            hidx_inj u ((hvs_mem u).mpr ((hp_cov u).mp hu))
              v ((hvs_mem v).mpr ((hp_cov v).mp hv)),
          List.nodup_singleton n, ?_⟩
        intro a ha b hb
        simp only [q, List.mem_map] at ha
        simp only [List.mem_singleton] at hb
        rcases ha with ⟨u, hu, rfl⟩
        subst hb
        have : vs.idxOf u < n := List.idxOf_lt_length_iff.mpr ((hvs_mem u).mpr ((hp_cov u).mp hu))
        omega
      · intro v
        simp only [List.mem_append, List.mem_singleton, q, List.mem_map]
        constructor
        · rintro (⟨u, hu, rfl⟩ | rfl)
          · have : vs.idxOf u < n :=
              List.idxOf_lt_length_iff.mpr ((hvs_mem u).mpr ((hp_cov u).mp hu))
            omega
          · omega
        · intro hv
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · left
            refine ⟨vs[v], (hp_cov _).mpr ((hvs_mem _).mp (List.getElem_mem hlt)), ?_⟩
            exact idxOf_getElem_of_nodup hvs_nd v hlt
          · right; rfl
      · cases p with
        | nil => simp at hp_head
        | cons a as =>
          have ha : a = x.source := Option.some.inj hp_head
          subst ha
          simp [q, vs, sourcedVertexList]
      · rw [List.isChain_append]
        refine ⟨?_, List.isChain_singleton n, ?_⟩
        · rw [isChain_map_iff]
          refine isChain_imp_of_nodup hp_nd hp_ch fun u hu v hv huv hedge => ?_
          apply List.mem_cons_of_mem
          refine List.mem_map.mpr ⟨(u, v), List.mem_filter.mpr ⟨hedge, decide_eq_true ?_⟩, rfl⟩
          exact ⟨(hvs_mem u).mpr ((hp_cov u).mp hu), (hvs_mem v).mpr ((hp_cov v).mp hv), huv⟩
        · intro a ha b hb
          have hbn : b = n := Option.some.inj (by simpa using hb.symm)
          subst hbn
          have haq : q.getLast? = some (vs.idxOf x.target) := by
            simp [q, List.getLast?_map, hp_last]
          rw [haq] at ha
          have hat : a = vs.idxOf x.target := Option.some.inj ha.symm
          subst hat
          exact List.mem_cons_self
  · have hnot : ¬ (x.source ∈ x.graph.vertices ∧ x.target ∈ x.graph.vertices) := by
      simpa using hmem
    constructor
    · rintro ⟨p, _, hp_cov, hp_head, hp_ch⟩
      have h0 : 0 ∈ p := (hp_cov 0).mpr (by decide)
      have h1 : 1 ∈ p := (hp_cov 1).mpr (by decide)
      cases p with
      | nil => simp at h0
      | cons a l =>
        cases l with
        | nil =>
          simp only [List.mem_singleton] at h0 h1
          omega
        | cons b l' =>
          have := (List.isChain_cons_cons.mp hp_ch).1
          cases this
    · rintro ⟨p, _, hp_cov, hp_head, hp_last, _⟩
      have hs : x.source ∈ x.graph.vertices :=
        (hp_cov x.source).mp (List.mem_of_head? hp_head)
      have ht : x.target ∈ x.graph.vertices :=
        (hp_cov x.target).mp (List.mem_of_getLast? hp_last)
      exact False.elim (hnot ⟨hs, ht⟩)

@[fun_prop]
theorem computableInPolyTime_sourcedVertexList :
    ComputableInPolyTime sourcedVertexList encPathInstance (encList encNat) := by
  unfold sourcedVertexList
  have hdedup : ComputableInPolyTime
      (fun x : PathInstance => x.graph.vertices.eraseDupsBy fun a b => decide (a = b))
      encPathInstance (encList encNat) := by
    refine ComputableInPolyTime.eraseDupsByWithInput (by fun_prop) ?_
    fun_prop
  have hfilt : ComputableInPolyTime
      (fun x : PathInstance =>
        (x.graph.vertices.eraseDupsBy fun a b => decide (a = b)).filter fun v =>
          decide (v ≠ x.source))
      encPathInstance (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hdedup ?_
    fun_prop
  fun_prop

@[fun_prop]
theorem computableInPolyTime_dirHamPathToSourced :
    ComputableInPolyTime dirHamPathToSourced encPathInstance encSourcedDigraph := by
  have hbranch : ComputableInPolyTime
      (fun x : PathInstance =>
        let vs := sourcedVertexList x
        let n := vs.length
        let origEdges :=
          (x.graph.edges.filter fun e => decide (e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2)).map
            fun e => (vs.idxOf e.1, vs.idxOf e.2)
        (⟨n + 1, (vs.idxOf x.target, n) :: origEdges⟩ : SourcedDigraph))
      encPathInstance encSourcedDigraph := by
    have hnU : ComputableInPolyTime (fun x : PathInstance => (sourcedVertexList x).length)
        encPathInstance encUnary := by fun_prop
    have hnPlus1U : ComputableInPolyTime
        (fun x : PathInstance => (sourcedVertexList x).length + 1)
        encPathInstance encUnary := by
      have hsucc : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary := by fun_prop
      exact hsucc.comp hnU
    have hnB : ComputableInPolyTime (fun x : PathInstance => (sourcedVertexList x).length)
        encPathInstance encNat := unary_to_binary.comp hnU
    have htIdxU : ComputableInPolyTime
        (fun x : PathInstance => (sourcedVertexList x).idxOf x.target)
        encPathInstance encUnary := by fun_prop
    have htIdxB : ComputableInPolyTime
        (fun x : PathInstance => (sourcedVertexList x).idxOf x.target)
        encPathInstance encNat := unary_to_binary.comp htIdxU
    have hfiltE : ComputableInPolyTime
        (fun x : PathInstance =>
          x.graph.edges.filter fun e =>
            decide (e.1 ∈ sourcedVertexList x ∧ e.2 ∈ sourcedVertexList x ∧ e.1 ≠ e.2))
        encPathInstance (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      fun_prop
    have hmapE : ComputableInPolyTime
        (fun x : PathInstance =>
          (x.graph.edges.filter fun e =>
            decide (e.1 ∈ sourcedVertexList x ∧ e.2 ∈ sourcedVertexList x ∧ e.1 ≠ e.2)).map
            fun e => ((sourcedVertexList x).idxOf e.1, (sourcedVertexList x).idxOf e.2))
        encPathInstance (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput hfiltE ?_
      have h1U : ComputableInPolyTime
          (fun p : PathInstance × (ℕ × ℕ) => (sourcedVertexList p.1).idxOf p.2.1)
          (encPair encPathInstance (encPair encNat encNat)) encUnary := by fun_prop
      have h2U : ComputableInPolyTime
          (fun p : PathInstance × (ℕ × ℕ) => (sourcedVertexList p.1).idxOf p.2.2)
          (encPair encPathInstance (encPair encNat encNat)) encUnary := by fun_prop
      exact (unary_to_binary.comp h1U).prod (unary_to_binary.comp h2U)
    have hhd : ComputableInPolyTime
        (fun x : PathInstance =>
          ((sourcedVertexList x).idxOf x.target, (sourcedVertexList x).length))
        encPathInstance (encPair encNat encNat) := htIdxB.prod hnB
    have hedges := (ComputableInPolyTime.cons (encPair encNat encNat)).comp (hhd.prod hmapE)
    exact encSourcedDigraph_mk_polyTime hnPlus1U hedges
  unfold dirHamPathToSourced
  exact ComputableInPolyTime.ite (by fun_prop) hbranch (by fun_prop)

theorem sourcedDirHamPath_npHard : NPHard encSourcedDigraph SourcedDirHamPath :=
  DirHamPath_npHard.trans
    ⟨dirHamPathToSourced, computableInPolyTime_dirHamPathToSourced,
      fun x => (dirHamPathToSourced_mem_iff x).symm⟩

end Papers.arxiv_2403_02198
