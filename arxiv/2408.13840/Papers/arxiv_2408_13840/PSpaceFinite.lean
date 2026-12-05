module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Prenex
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Logics.Propositional.QBF
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Fintype.Pi

/-!
# `PSPACE` Upper Bound for Finite Structures (`lem:Pspace`)

Proves Lemma `lem:Pspace` (`main.tex:177-179`) unconditionally under standard Lean axioms via a
single-pass `flatMap` polynomial-time reduction from `MC(B)` to `TQBF`, together with shared QBF
disjunction helpers reused by `PSpace.lean`.

## Main results

* `Papers.arxiv_2408_13840.qbfDisj`: disjunction of a list of QBFs.
* `Papers.arxiv_2408_13840.mem_PSPACE_MC_of_finite`: Lemma `lem:Pspace` (`main.tex:177-179`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

section QBFHelpers

/-- Disjunction of a list of QBFs, `QBF.bot` for the empty list. -/
@[expose] def qbfDisj (l : List (QBF ℕ)) : QBF ℕ :=
  l.foldr QBF.or QBF.bot

theorem eval_qbfDisj (σ : ℕ → Bool) (l : List (QBF ℕ)) :
    (qbfDisj l).eval σ = l.any (·.eval σ) := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
    change (φ.or (qbfDisj l)).eval σ = _
    simp [ih]

theorem mem_freeVars_qbfDisj {l : List (QBF ℕ)} {x : ℕ} :
    x ∈ (qbfDisj l).freeVars ↔ ∃ φ ∈ l, x ∈ φ.freeVars := by
  induction l with
  | nil => simp [qbfDisj]
  | cons φ l ih =>
    change x ∈ (φ.or (qbfDisj l)).freeVars ↔ _
    simp [ih]

theorem tokens_qbfDisj (l : List (QBF ℕ)) :
    (qbfDisj l).tokens =
      l.flatMap (fun φ => (QBF.Kind.or, 0) :: φ.tokens) ++ [(QBF.Kind.bot, 0)] := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
    change (φ.or (qbfDisj l)).tokens = _
    simp [QBF.tokens, ih]

theorem polyTime_congr_pspace {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext hfg
  rwa [← heq]

theorem computableInPolyTime_qbfDisj {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List (QBF ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encQBF)) :
    ComputableInPolyTime (fun x => qbfDisj (l x)) encIn encQBF :=
  TQBF.computableInPolyTime_of_tokens
    (l := fun x => (l x).flatMap (fun φ => (QBF.Kind.or, 0) :: φ.tokens) ++ [(QBF.Kind.bot, 0)])
    (by fun_prop) fun _ => tokens_qbfDisj _

theorem computableInPolyTime_encPEFSentence_tokens {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun s : PEFSentence L => s.formula.tokens v)
      (encPEFSentence v) (encList encPEFToken) := by
  obtain ⟨t, s, htB, hsB, k, St, hfin, tm, htm⟩ :=
    ComputableInPolyTime.id' (encIn := encList encPEFToken)
  exact ⟨t, s, htB, hsB, k, St, hfin, tm, fun x => htm (x.formula.tokens v)⟩

theorem computableInPolyTime_powConst {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ∀ k : ℕ, ComputableInPolyTime (fun x => (f x) ^ k) encIn encNat
  | 0 => polyTime_congr_pspace (ComputableInPolyTime.const 1) fun _ => by simp
  | k + 1 =>
    polyTime_congr_pspace
      (ComputableInPolyTime.binary_mul' (computableInPolyTime_powConst hf k) hf)
      fun _ => by rw [pow_succ]

end QBFHelpers

/-! ### Lemma `lem:Pspace`: Finite structures (`main.tex:177-179`) -/

section FinitePSpace

variable {L : Language.{0, 0}} (v : Vocabulary L)

/-- Bit width `max 1 (Nat.size m)` for representing elements of `Fin m` in binary. -/
private def finBitWidth (m : ℕ) : ℕ := max 1 (Nat.size m)

private theorem lt_two_pow_finBitWidth {m j : ℕ} (hj : j < m) : j < 2 ^ finBitWidth m := by
  have h1 : m ≤ 2 ^ Nat.size m := Nat.le_of_lt (Nat.lt_size_self m)
  have h2 : 2 ^ Nat.size m ≤ 2 ^ finBitWidth m :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

/-- QBF asserting that the `b` Boolean variables `b * x, ..., b * x + b - 1` encode `j`. -/
private def finEqConst (b x j : ℕ) : QBF ℕ :=
  QBF.conj ((List.range b).map fun k => QBF.lit (b * x + k) (j.testBit k))

private theorem eval_finEqConst_iff (b x j : ℕ) (σ : ℕ → Bool) :
    (finEqConst b x j).eval σ = true ↔ ∀ k < b, σ (b * x + k) = j.testBit k := by
  simp [finEqConst, List.all_map, Function.comp_def]

private theorem freeVars_finEqConst (b x j : ℕ) :
    ∀ z ∈ (finEqConst b x j).freeVars, ∃ k < b, z = b * x + k := by
  intro z hz
  rw [finEqConst, QBF.mem_freeVars_conj] at hz
  obtain ⟨φ, hφ, hz⟩ := hz
  rw [List.mem_map] at hφ
  obtain ⟨k, hk, rfl⟩ := hφ
  rw [List.mem_range] at hk
  rw [QBF.freeVars_lit, Finset.mem_singleton] at hz
  exact ⟨k, hk, hz⟩

private theorem finEqConst_unique {b x j₁ j₂ : ℕ} {σ : ℕ → Bool}
    (h1 : j₁ < 2 ^ b) (h2 : j₂ < 2 ^ b)
    (he1 : (finEqConst b x j₁).eval σ = true) (he2 : (finEqConst b x j₂).eval σ = true) :
    j₁ = j₂ := by
  rw [eval_finEqConst_iff] at he1 he2
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < b
  · rw [← he1 k hk, ← he2 k hk]
  · have hlt1 : j₁ < 2 ^ k := h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : j₂ < 2 ^ k := h2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

/-- QBF asserting that the `b` Boolean variables of `x` encode some `j < m`. -/
private def finInRange (m b x : ℕ) : QBF ℕ :=
  qbfDisj ((List.range m).map (finEqConst b x))

private theorem eval_finInRange_iff (m b x : ℕ) (σ : ℕ → Bool) :
    (finInRange m b x).eval σ = true ↔ ∃ j < m, (finEqConst b x j).eval σ = true := by
  simp [finInRange, eval_qbfDisj]

private theorem freeVars_finInRange (m b x : ℕ) :
    ∀ z ∈ (finInRange m b x).freeVars, ∃ k < b, z = b * x + k := by
  intro z hz
  rw [finInRange, mem_freeVars_qbfDisj] at hz
  obtain ⟨φ, hφ, hz⟩ := hz
  rw [List.mem_map] at hφ
  obtain ⟨j, _, rfl⟩ := hφ
  exact freeVars_finEqConst b x j z hz

/-- Fixed constant table of tuples `t ∈ (Fin m)^k` satisfying relation `idx` of `B`. -/
private noncomputable def finGoodTuples {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B)
    (idx : Fin v.count) : List (List ℕ) :=
  let _ := Classical.decPred fun t : Fin (v.symbol idx).1 → Fin m =>
    Structure.RelMap (v.symbol idx).2 (e ∘ t)
  ((Finset.univ.filter fun t : Fin (v.symbol idx).1 → Fin m =>
      Structure.RelMap (v.symbol idx).2 (e ∘ t)).toList).map fun t =>
    List.ofFn fun i => (t i).1

/-- QBF encoding an atomic relation `idx(args)` over `Fin m`. -/
private noncomputable def finRelQBF {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B)
    (b : ℕ) (idx : Fin v.count) (args : List ℕ) : QBF ℕ :=
  let k := (v.symbol idx).1
  qbfDisj ((finGoodTuples v e idx).map fun vals =>
    QBF.conj ((List.range k).map fun i => finEqConst b (args.getD i 0) (vals.getD i 0)))

/-- Direct translation of any `PEFFormula L` into `QBF ℕ` over a finite structure `B ≃ Fin m`. -/
private noncomputable def trFin {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B) :
    PEFFormula L → QBF ℕ
  | .rel r args =>
    let idx : Fin v.count := ⟨v.index ⟨_, r⟩, v.index_lt ⟨_, r⟩⟩
    finRelQBF v e (finBitWidth m) idx (List.ofFn args)
  | .and φ ψ => (trFin e φ).and (trFin e ψ)
  | .or φ ψ => (trFin e φ).or (trFin e ψ)
  | .all x φ =>
    let b := finBitWidth m
    QBF.alls ((List.range b).map fun k => b * x + k) (QBF.imp (finInRange m b x) (trFin e φ))
  | .ex x φ =>
    let b := finBitWidth m
    QBF.exs ((List.range b).map fun k => b * x + k) (QBF.and (finInRange m b x) (trFin e φ))

/-- Token-level expansion of a single `PEFToken` into QBF tokens for `trFin`. -/
private noncomputable def trFinToken {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B)
    (t : PEFToken) : List (QBF.Kind × ℕ) :=
  let b := finBitWidth m
  match t.1 with
  | .rel =>
    if h : t.2.1 < v.count then
      (finRelQBF v e b ⟨t.2.1, h⟩ t.2.2).tokens
    else [(.bot, 0)]
  | .and => [(.and, 0)]
  | .or => [(.or, 0)]
  | .all =>
    ((List.range b).map fun k => (QBF.Kind.all, b * t.2.1 + k)) ++
      [(.or, 0), (.not, 0)] ++ (finInRange m b t.2.1).tokens
  | .ex =>
    ((List.range b).map fun k => (QBF.Kind.ex, b * t.2.1 + k)) ++
      [(.and, 0)] ++ (finInRange m b t.2.1).tokens

private theorem tokens_trFin {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B) :
    ∀ φ : PEFFormula L, (trFin v e φ).tokens = (φ.tokens v).flatMap (trFinToken v e)
  | .rel r args => by
    have hlt := v.index_lt ⟨_, r⟩
    simp [trFin, trFinToken, hlt]
  | .and φ ψ => by
    simp [trFin, trFinToken, QBF.tokens, tokens_trFin e φ, tokens_trFin e ψ]
  | .or φ ψ => by
    simp [trFin, trFinToken, QBF.tokens, tokens_trFin e φ, tokens_trFin e ψ]
  | .all x φ => by
    simp [trFin, trFinToken, QBF.tokens_alls, QBF.imp, QBF.tokens,
      tokens_trFin e φ, List.append_assoc]
  | .ex x φ => by
    simp [trFin, trFinToken, QBF.tokens_exs, QBF.tokens,
      tokens_trFin e φ, List.append_assoc]

private theorem freeVars_trFin {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B) :
    ∀ (φ : PEFFormula L) (z : ℕ), z ∈ (trFin v e φ).freeVars →
      ∃ x ∈ φ.freeVars, ∃ k < finBitWidth m, z = finBitWidth m * x + k
  | .rel r args, z, hz => by
    dsimp only [trFin, finRelQBF] at hz
    rw [mem_freeVars_qbfDisj] at hz
    obtain ⟨φc, hφc, hz⟩ := hz
    rw [List.mem_map] at hφc
    obtain ⟨vals, _, rfl⟩ := hφc
    rw [QBF.mem_freeVars_conj] at hz
    obtain ⟨φe, hφe, hz⟩ := hz
    rw [List.mem_map] at hφe
    obtain ⟨i, hi, rfl⟩ := hφe
    rw [List.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := freeVars_finEqConst _ _ _ z hz
    have hsym : (v.symbol ⟨v.index ⟨_, r⟩, v.index_lt ⟨_, r⟩⟩).1 = _ :=
      congrArg Sigma.fst (v.symbol.apply_symm_apply ⟨_, r⟩)
    dsimp only at hsym
    have hget : (List.ofFn args).getD i 0 = args ⟨i, by omega⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
    rw [hget]
    exact ⟨args ⟨i, by omega⟩, by simp, k, hk, rfl⟩
  | .and φ ψ, z, hz | .or φ ψ, z, hz => by
    simp only [trFin, QBF.freeVars_and, QBF.freeVars_or, Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨x, hx, h⟩ := freeVars_trFin e φ z hz
      exact ⟨x, Finset.mem_union_left _ hx, h⟩
    · obtain ⟨x, hx, h⟩ := freeVars_trFin e ψ z hz
      exact ⟨x, Finset.mem_union_right _ hx, h⟩
  | .all x φ, z, hz => by
    simp only [trFin, QBF.freeVars_alls, QBF.freeVars_imp, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_range] at hz
    obtain ⟨hz1 | hz2, hnot⟩ := hz
    · obtain ⟨k, hk, rfl⟩ := freeVars_finInRange m (finBitWidth m) x z hz1
      exact absurd ⟨k, hk, rfl⟩ hnot
    · obtain ⟨y, hy, k, hk, rfl⟩ := freeVars_trFin e φ z hz2
      have hyx : y ≠ x := by
        rintro rfl
        exact hnot ⟨k, hk, rfl⟩
      exact ⟨y, by simp [hyx, hy], k, hk, rfl⟩
  | .ex x φ, z, hz => by
    simp only [trFin, QBF.freeVars_exs, QBF.freeVars_and, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_range] at hz
    obtain ⟨hz1 | hz2, hnot⟩ := hz
    · obtain ⟨k, hk, rfl⟩ := freeVars_finInRange m (finBitWidth m) x z hz1
      exact absurd ⟨k, hk, rfl⟩ hnot
    · obtain ⟨y, hy, k, hk, rfl⟩ := freeVars_trFin e φ z hz2
      have hyx : y ≠ x := by
        rintro rfl
        exact hnot ⟨k, hk, rfl⟩
      exact ⟨y, by simp [hyx, hy], k, hk, rfl⟩

private theorem eval_trFin_iff {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B) :
    ∀ (φ : PEFFormula L) (σ : ℕ → Bool) (ρ : ℕ → Fin m),
      (∀ x ∈ φ.freeVars, (finEqConst (finBitWidth m) x (ρ x).1).eval σ = true) →
      ((trFin v e φ).eval σ = true ↔ φ.Realize B (fun x => e (ρ x)))
  | .rel r args, σ, ρ, hfree => by
    set idx : Fin v.count := ⟨v.index ⟨_, r⟩, v.index_lt ⟨_, r⟩⟩
    have hsym : v.symbol idx = ⟨_, r⟩ := v.symbol.apply_symm_apply ⟨_, r⟩
    have harity := congrArg Sigma.fst hsym
    dsimp only at harity
    dsimp only [trFin, finRelQBF]
    rw [eval_qbfDisj, List.any_eq_true]
    simp only [List.mem_map, finGoodTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hall⟩
      simp only [QBF.eval_conj, List.all_eq_true, List.mem_map, List.mem_range] at hall
      have heq : ∀ i : Fin (v.symbol idx).1, t i = ρ (args ⟨i.1, by omega⟩) := by
        intro i
        have hi := hall _ ⟨i.1, i.2, rfl⟩
        have hg1 : (List.ofFn args).getD i.1 0 = args ⟨i.1, by omega⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega),
            Option.getD_some]
        have hg2 : (List.ofFn fun j => (t j).1).getD i.1 0 = (t i).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.2, Option.getD_some]
        rw [hg1, hg2] at hi
        have hρ := hfree (args ⟨i.1, by omega⟩) (by simp)
        exact Fin.ext (finEqConst_unique (lt_two_pow_finBitWidth (t i).2)
          (lt_two_pow_finBitWidth (ρ _).2) hi hρ)
      have hcast : ∀ (s : Σ n, L.Relations n) (hs : s = ⟨_, r⟩)
          (t : Fin s.1 → Fin m),
          Structure.RelMap s.2 (e ∘ t) →
          (∀ i : Fin s.1, t i = ρ (args ⟨i.1, by cases hs; exact i.2⟩)) →
          Structure.RelMap r (fun i => e (ρ (args i))) := by
        rintro ⟨n, r'⟩ hs t' ht' heq'
        cases hs
        have hfun : (fun i => e (ρ (args i))) = e ∘ t' := by
          funext i; exact congrArg e (heq' i).symm
        rwa [hfun]
      exact hcast _ hsym t ht heq
    · intro hreal
      have hcast : ∀ (s : Σ n, L.Relations n) (hs : s = ⟨_, r⟩),
          Structure.RelMap r (fun i => e (ρ (args i))) →
          ∃ t : Fin s.1 → Fin m, Structure.RelMap s.2 (e ∘ t) ∧
            ∀ i : Fin s.1, t i = ρ (args ⟨i.1, by cases hs; exact i.2⟩) := by
        rintro ⟨n, r'⟩ hs hr
        cases hs
        exact ⟨fun i => ρ (args i), hr, fun _ => rfl⟩
      obtain ⟨t, ht, heq⟩ := hcast _ hsym hreal
      refine ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
      simp only [QBF.eval_conj, List.all_eq_true, List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < (v.symbol idx).1 := hi
      have hg1 : (List.ofFn args).getD i 0 = args ⟨i, by omega⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega),
          Option.getD_some]
      have hg2 : (List.ofFn fun j => (t j).1).getD i 0 = (t ⟨i, hi'⟩).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi', Option.getD_some]
      rw [hg1, hg2, heq ⟨i, hi'⟩]
      exact hfree (args ⟨i, by omega⟩) (by simp)
  | .and φ ψ, σ, ρ, hfree => by
    simp only [trFin, QBF.eval_and, Bool.and_eq_true, PEFFormula.realize_and]
    exact and_congr
      (eval_trFin_iff e φ σ ρ fun x hx => hfree x (Finset.mem_union_left _ hx))
      (eval_trFin_iff e ψ σ ρ fun x hx => hfree x (Finset.mem_union_right _ hx))
  | .or φ ψ, σ, ρ, hfree => by
    simp only [trFin, QBF.eval_or, Bool.or_eq_true, PEFFormula.realize_or]
    exact or_congr
      (eval_trFin_iff e φ σ ρ fun x hx => hfree x (Finset.mem_union_left _ hx))
      (eval_trFin_iff e ψ σ ρ fun x hx => hfree x (Finset.mem_union_right _ hx))
  | .all x φ, σ, ρ, hfree => by
    set b := finBitWidth m
    have hbpos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    simp only [trFin, QBF.eval_alls_eq_true_iff, QBF.eval_imp, Bool.or_eq_true,
      Bool.not_eq_true', PEFFormula.realize_all]
    constructor
    · intro h a
      set j : Fin m := e.symm a
      let τ : ℕ → Bool := fun z =>
        if h1 : b * x ≤ z ∧ z < b * x + b then j.1.testBit (z - b * x) else σ z
      have hτagree : ∀ z ∉ (List.range b).map (fun k => b * x + k), τ z = σ z := by
        intro z hz
        dsimp only [τ]
        rw [dite_eq_right]
        intro h1
        exact hz (List.mem_map.mpr ⟨z - b * x, List.mem_range.mpr (by omega), by omega⟩)
      have hτj : (finEqConst b x j.1).eval τ = true := by
        rw [eval_finEqConst_iff]
        intro k hk
        dsimp only [τ]
        rw [dite_eq_left ⟨by omega, by omega⟩]
        simp
      have hτin : (finInRange m b x).eval τ = true :=
        (eval_finInRange_iff m b x τ).mpr ⟨j.1, j.2, hτj⟩
      rcases h τ hτagree with hbad | hok
      · rw [hτin] at hbad; exact Bool.noConfusion hbad
      · have hfree' : ∀ y ∈ φ.freeVars,
            (finEqConst b y (Function.update ρ x j y).1).eval τ = true := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx; simpa using hτj
          · rw [Function.update_of_ne hyx, eval_finEqConst_iff]
            intro k hk
            have hdisj : b * y + k ∉ (List.range b).map (fun k' => b * x + k') := by
              rw [List.mem_map]
              rintro ⟨k', hk', heq⟩
              rw [List.mem_range] at hk'
              have hdiv : (b * x + k') / b = (b * y + k) / b := congrArg (· / b) heq
              rw [Nat.mul_add_div hbpos, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hk',
                Nat.div_eq_of_lt hk] at hdiv
              exact hyx (by omega)
            rw [hτagree _ hdisj]
            exact (eval_finEqConst_iff b y _ σ).mp
              (hfree y (by simp [hyx, hy])) k hk
        have hr := (eval_trFin_iff e φ τ (Function.update ρ x j) hfree').mp hok
        have hfun : (fun y => e (Function.update ρ x j y)) =
            Function.update (fun y => e (ρ y)) x a :=
          by funext y; by_cases hyx : y = x <;> simp [hyx, j]
        rwa [hfun] at hr
    · intro h τ hτagree
      by_cases hin : (finInRange m b x).eval τ = true
      · right
        obtain ⟨j, hjm, hτj⟩ := (eval_finInRange_iff m b x τ).mp hin
        have hfree' : ∀ y ∈ φ.freeVars,
            (finEqConst b y (Function.update ρ x ⟨j, hjm⟩ y).1).eval τ = true := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx; simpa using hτj
          · rw [Function.update_of_ne hyx, eval_finEqConst_iff]
            intro k hk
            have hdisj : b * y + k ∉ (List.range b).map (fun k' => b * x + k') := by
              rw [List.mem_map]
              rintro ⟨k', hk', heq⟩
              rw [List.mem_range] at hk'
              have hdiv : (b * x + k') / b = (b * y + k) / b := congrArg (· / b) heq
              rw [Nat.mul_add_div hbpos, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hk',
                Nat.div_eq_of_lt hk] at hdiv
              exact hyx (by omega)
            rw [hτagree _ hdisj]
            exact (eval_finEqConst_iff b y _ σ).mp
              (hfree y (by simp [hyx, hy])) k hk
        have hfun : (fun y => e (Function.update ρ x ⟨j, hjm⟩ y)) =
            Function.update (fun y => e (ρ y)) x (e ⟨j, hjm⟩) := by
          funext y; by_cases hyx : y = x <;> simp [hyx]
        exact (eval_trFin_iff e φ τ (Function.update ρ x ⟨j, hjm⟩) hfree').mpr
          (hfun ▸ h (e ⟨j, hjm⟩))
      · left; exact Bool.eq_false_iff.mpr hin
  | .ex x φ, σ, ρ, hfree => by
    set b := finBitWidth m
    have hbpos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    simp only [trFin, QBF.eval_exs_eq_true_iff, QBF.eval_and, Bool.and_eq_true,
      PEFFormula.realize_ex]
    constructor
    · rintro ⟨τ, hτagree, hin, hok⟩
      obtain ⟨j, hjm, hτj⟩ := (eval_finInRange_iff m b x τ).mp hin
      refine ⟨e ⟨j, hjm⟩, ?_⟩
      have hfree' : ∀ y ∈ φ.freeVars,
          (finEqConst b y (Function.update ρ x ⟨j, hjm⟩ y).1).eval τ = true := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simpa using hτj
        · rw [Function.update_of_ne hyx, eval_finEqConst_iff]
          intro k hk
          have hdisj : b * y + k ∉ (List.range b).map (fun k' => b * x + k') := by
            rw [List.mem_map]
            rintro ⟨k', hk', heq⟩
            rw [List.mem_range] at hk'
            have hdiv : (b * x + k') / b = (b * y + k) / b := congrArg (· / b) heq
            rw [Nat.mul_add_div hbpos, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hk',
              Nat.div_eq_of_lt hk] at hdiv
            exact hyx (by omega)
          rw [hτagree _ hdisj]
          exact (eval_finEqConst_iff b y _ σ).mp (hfree y (by simp [hyx, hy]))
            k hk
      have hfun : (fun y => e (Function.update ρ x ⟨j, hjm⟩ y)) =
          Function.update (fun y => e (ρ y)) x (e ⟨j, hjm⟩) := by
        funext y; by_cases hyx : y = x <;> simp [hyx]
      exact hfun ▸ (eval_trFin_iff e φ τ (Function.update ρ x ⟨j, hjm⟩) hfree').mp hok
    · rintro ⟨a, ha⟩
      set j : Fin m := e.symm a
      let τ : ℕ → Bool := fun z =>
        if h1 : b * x ≤ z ∧ z < b * x + b then j.1.testBit (z - b * x) else σ z
      have hτagree : ∀ z ∉ (List.range b).map (fun k => b * x + k), τ z = σ z := by
        intro z hz
        dsimp only [τ]
        rw [dite_eq_right]
        intro h1
        exact hz (List.mem_map.mpr ⟨z - b * x, List.mem_range.mpr (by omega), by omega⟩)
      have hτj : (finEqConst b x j.1).eval τ = true := by
        rw [eval_finEqConst_iff]
        intro k hk
        dsimp only [τ]
        rw [dite_eq_left ⟨by omega, by omega⟩]
        simp
      have hfree' : ∀ y ∈ φ.freeVars,
          (finEqConst b y (Function.update ρ x j y).1).eval τ = true := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simpa using hτj
        · rw [Function.update_of_ne hyx, eval_finEqConst_iff]
          intro k hk
          have hdisj : b * y + k ∉ (List.range b).map (fun k' => b * x + k') := by
            rw [List.mem_map]
            rintro ⟨k', hk', heq⟩
            rw [List.mem_range] at hk'
            have hdiv : (b * x + k') / b = (b * y + k) / b := congrArg (· / b) heq
            rw [Nat.mul_add_div hbpos, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hk',
              Nat.div_eq_of_lt hk] at hdiv
            exact hyx (by omega)
          rw [hτagree _ hdisj]
          exact (eval_finEqConst_iff b y _ σ).mp (hfree y (by simp [hyx, hy]))
            k hk
      have hfun : (fun y => e (Function.update ρ x j y)) = Function.update (fun y => e (ρ y)) x a :=
        by funext y; by_cases hyx : y = x <;> simp [hyx, j]
      exact ⟨τ, hτagree, (eval_finInRange_iff m b x τ).mpr ⟨j.1, j.2, hτj⟩,
        (eval_trFin_iff e φ τ (Function.update ρ x j) hfree').mpr (hfun ▸ ha)⟩

private theorem computableInPolyTime_finEqConst (b j : ℕ) :
    ComputableInPolyTime (fun x : ℕ => finEqConst b x j) encNat encQBF := by
  unfold finEqConst
  apply TQBF.computableInPolyTime_conj
  exact ComputableInPolyTime.mapConst (List.range b) fun k _ => by
    have hv : ComputableInPolyTime (fun x : ℕ => b * x + k) encNat encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const b) ComputableInPolyTime.id')
        (ComputableInPolyTime.const k)
    exact TQBF.computableInPolyTime_lit hv (ComputableInPolyTime.const (j.testBit k))

private theorem computableInPolyTime_finInRange (m b : ℕ) :
    ComputableInPolyTime (fun x : ℕ => finInRange m b x) encNat encQBF := by
  unfold finInRange
  apply computableInPolyTime_qbfDisj
  exact ComputableInPolyTime.mapConst (List.range m) fun j _ =>
    computableInPolyTime_finEqConst b j

private theorem computableInPolyTime_finRelQBF {B : Type*} [L.Structure B] {m : ℕ}
    (e : Fin m ≃ B) (b : ℕ) (idx : Fin v.count) :
    ComputableInPolyTime (fun args : List ℕ => finRelQBF v e b idx args)
      (encList encNat) encQBF := by
  unfold finRelQBF
  apply computableInPolyTime_qbfDisj
  refine ComputableInPolyTime.mapConst (finGoodTuples v e idx) fun vals _ => ?_
  apply TQBF.computableInPolyTime_conj
  refine ComputableInPolyTime.mapConst (List.range (v.symbol idx).1) fun i _ => ?_
  have harg : ComputableInPolyTime (fun args : List ℕ => args.getD i 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      ComputableInPolyTime.id' (ComputableInPolyTime.const i)
  exact (computableInPolyTime_finEqConst b (vals.getD i 0)).comp harg

private noncomputable def trFinRel {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B)
    (t : PEFToken) : List (QBF.Kind × ℕ) :=
  if h : t.2.1 < v.count then (finRelQBF v e (finBitWidth m) ⟨t.2.1, h⟩ t.2.2).tokens
  else [(.bot, 0)]

private def trFinAll (m : ℕ) (t : PEFToken) : List (QBF.Kind × ℕ) :=
  let b := finBitWidth m
  ((List.range b).map fun k => (QBF.Kind.all, b * t.2.1 + k)) ++
    [(.or, 0), (.not, 0)] ++ (finInRange m b t.2.1).tokens

private def trFinEx (m : ℕ) (t : PEFToken) : List (QBF.Kind × ℕ) :=
  let b := finBitWidth m
  ((List.range b).map fun k => (QBF.Kind.ex, b * t.2.1 + k)) ++
    [(.and, 0)] ++ (finInRange m b t.2.1).tokens

private theorem computableInPolyTime_trFinRel {B : Type*} [L.Structure B] {m : ℕ} (e : Fin m ≃ B) :
    ComputableInPolyTime (trFinRel v e) encPEFToken (encList TQBF.encToken) := by
  set b := finBitWidth m
  have hpay : ComputableInPolyTime (fun t : PEFToken => t.2.1) encPEFToken encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hargs : ComputableInPolyTime (fun t : PEFToken => t.2.2) encPEFToken (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have haux : ∀ (k : ℕ) (hk : k ≤ v.count),
      ComputableInPolyTime
        (fun t : PEFToken =>
          if h : t.2.1 < k then (finRelQBF v e b ⟨t.2.1, lt_of_lt_of_le h hk⟩ t.2.2).tokens
          else [(.bot, 0)])
        encPEFToken (encList TQBF.encToken) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact polyTime_congr_pspace (ComputableInPolyTime.const [(.bot, 0)]) fun t => by simp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hcur : ComputableInPolyTime
          (fun t : PEFToken => (finRelQBF v e b ⟨k, hk⟩ t.2.2).tokens)
          encPEFToken (encList TQBF.encToken) :=
        TQBF.computableInPolyTime_tokens.comp ((computableInPolyTime_finRelQBF v e b ⟨k, hk⟩).comp
          hargs)
      have heq := ComputableInPolyTime.decide_eq' hpay (ComputableInPolyTime.const k)
      exact polyTime_congr_pspace (heq.ite hcur hprev) fun t => by
        by_cases htk : t.2.1 = k
        · subst htk; simp
        · by_cases hlt : t.2.1 < k
          · simp [htk, hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ t.2.1 < k + 1 := by omega
            simp [htk, hlt, hnot]
  exact polyTime_congr_pspace (haux v.count le_rfl) fun _ => rfl

private theorem computableInPolyTime_trFinAll (m : ℕ) :
    ComputableInPolyTime (trFinAll m) encPEFToken (encList TQBF.encToken) := by
  set b := finBitWidth m
  have hpay : ComputableInPolyTime (fun t : PEFToken => t.2.1) encPEFToken encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hallVars : ComputableInPolyTime
      (fun t : PEFToken => (List.range b).map fun k => (QBF.Kind.all, b * t.2.1 + k))
      encPEFToken (encList TQBF.encToken) :=
    ComputableInPolyTime.mapConst (List.range b) fun k _ =>
      (ComputableInPolyTime.const (encOut := TQBF.encKind) QBF.Kind.all).prod
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const b) hpay)
          (ComputableInPolyTime.const k))
  have hrange : ComputableInPolyTime
      (fun t : PEFToken => (finInRange m b t.2.1).tokens) encPEFToken (encList TQBF.encToken) :=
    TQBF.computableInPolyTime_tokens.comp ((computableInPolyTime_finInRange m b).comp hpay)
  exact polyTime_congr_pspace
    ((ComputableInPolyTime.listAppend _).comp
      (((ComputableInPolyTime.listAppend _).comp
        (hallVars.prod (ComputableInPolyTime.const [(.or, 0), (.not, 0)]))).prod hrange))
    fun _ => rfl

private theorem computableInPolyTime_trFinEx (m : ℕ) :
    ComputableInPolyTime (trFinEx m) encPEFToken (encList TQBF.encToken) := by
  set b := finBitWidth m
  have hpay : ComputableInPolyTime (fun t : PEFToken => t.2.1) encPEFToken encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hexVars : ComputableInPolyTime
      (fun t : PEFToken => (List.range b).map fun k => (QBF.Kind.ex, b * t.2.1 + k))
      encPEFToken (encList TQBF.encToken) :=
    ComputableInPolyTime.mapConst (List.range b) fun k _ =>
      (ComputableInPolyTime.const (encOut := TQBF.encKind) QBF.Kind.ex).prod
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const b) hpay)
          (ComputableInPolyTime.const k))
  have hrange : ComputableInPolyTime
      (fun t : PEFToken => (finInRange m b t.2.1).tokens) encPEFToken (encList TQBF.encToken) :=
    TQBF.computableInPolyTime_tokens.comp ((computableInPolyTime_finInRange m b).comp hpay)
  exact polyTime_congr_pspace
    ((ComputableInPolyTime.listAppend _).comp
      (((ComputableInPolyTime.listAppend _).comp
        (hexVars.prod (ComputableInPolyTime.const [(.and, 0)]))).prod hrange))
    fun _ => rfl

private theorem computableInPolyTime_trFinToken {B : Type*} [L.Structure B] {m : ℕ}
    (e : Fin m ≃ B) :
    ComputableInPolyTime (trFinToken v e) encPEFToken (encList TQBF.encToken) := by
  have hkind : ComputableInPolyTime (fun t : PEFToken => t.1) encPEFToken encPEFKind :=
    ComputableInPolyTime.fst _ _
  have hcRel := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.rel)
  have hcAnd := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.and)
  have hcOr := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.or)
  have hcAll := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.all)
  have h1 := hcAll.ite (computableInPolyTime_trFinAll m) (computableInPolyTime_trFinEx m)
  have h2 := hcOr.ite (ComputableInPolyTime.const [(.or, 0)]) h1
  have h3 := hcAnd.ite (ComputableInPolyTime.const [(.and, 0)]) h2
  have h4 := hcRel.ite (computableInPolyTime_trFinRel v e) h3
  exact polyTime_congr_pspace h4 fun t => by rcases t with ⟨k, pay, args⟩; cases k <;> rfl

/-- **Lemma `lem:Pspace`** (`main.tex:177-179`): For every finite nonempty relational structure
`B` over a finite vocabulary `v`, `MC(B) ∈ PSPACE`. -/
theorem mem_PSPACE_MC_of_finite {B : Type*} [Finite B] [Nonempty B] [L.Structure B] :
    MC L B ∈ PSPACE (encPEFSentence v) := by
  have := Fintype.ofFinite B
  set m := Fintype.card B
  have hm : 0 < m := Fintype.card_pos
  let e : Fin m ≃ B := (Fintype.equivFin B).symm
  refine PolyTimeReducible.mem_PSPACE (encB := encQBF) (B := TQBF) ?_ TQBF_mem_PSPACE
  refine ⟨fun s => trFin v e s.formula, ?_, ?_⟩
  · refine TQBF.computableInPolyTime_of_tokens
      (l := fun s => (s.formula.tokens v).flatMap (trFinToken v e)) ?_
      fun s => tokens_trFin v e s.formula
    have hstep : ComputableInPolyTime (fun p : Bool × PEFToken => trFinToken v e p.2)
        (encPair encBool encPEFToken) (encList TQBF.encToken) :=
      polyTime_congr_pspace ((computableInPolyTime_trFinToken v e).comp
        (ComputableInPolyTime.snd encBool encPEFToken)) fun _ => rfl
    exact ComputableInPolyTime.flatMapWith hstep (ComputableInPolyTime.const false)
      (computableInPolyTime_encPEFSentence_tokens v)
  · intro s
    have hcl : (trFin v e s.formula).Closed := by
      rw [QBF.Closed, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨x, hx, _⟩ := freeVars_trFin v e s.formula z hz
      rw [s.closed] at hx
      exact Finset.notMem_empty x hx
    rw [mem_TQBF_iff_of_closed hcl (fun _ => false)]
    have hev := eval_trFin_iff v e s.formula (fun _ => false) (fun _ => ⟨0, hm⟩)
      (fun x hx => by rw [s.closed] at hx; exact absurd hx (Finset.notMem_empty x))
    rw [hev]
    exact ⟨fun h => h _,
      fun h => (PEFFormula.models_iff_realize_of_closed s.closed (fun _ => e ⟨0, hm⟩)).mpr h⟩

end FinitePSpace

end Papers.arxiv_2408_13840
