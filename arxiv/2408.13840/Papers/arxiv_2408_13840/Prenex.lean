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

public import Papers.arxiv_2408_13840.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Prenex Normal Form and Quantifier-Free Evaluation

Converts arbitrary positive equality-free sentences `s : PEFSentence L` into semantically
equivalent prenex form `applyPrefix (prenexPrefix s) (prenexMatrix s)` with distinct bound
variables `0, 1, ..., q - 1` and quantifier-free matrix `prenexMatrix s`, together with a
polynomial-time token-level realization and a polynomial-time reverse-fold evaluator for
quantifier-free positive equality-free formulas.

## Main definitions

* `Papers.arxiv_2408_13840.PEFFormula.IsQF`: quantifier-free predicate on `PEFFormula L`.
* `Papers.arxiv_2408_13840.prenexKinds`, `Papers.arxiv_2408_13840.prenexPrefix`,
  `Papers.arxiv_2408_13840.prenexMatrix`: canonical capture-free prenex normal form.
* `Papers.arxiv_2408_13840.evalQFTokens`: reverse-fold evaluator for quantifier-free token lists.

## Main results

* `Papers.arxiv_2408_13840.models_prenex_iff`: on any nonempty structure, `s.Models B` iff
  `(applyPrefix (prenexPrefix s) (prenexMatrix s)).Models B`.
* `Papers.arxiv_2408_13840.computableInPolyTime_prenex`: computing the prenex quantifier-kind
  list and quantifier-free matrix tokens is polynomial-time.
* `Papers.arxiv_2408_13840.evalQFTokens_eq_true_iff` and
  `Papers.arxiv_2408_13840.computableInPolyTime_evalQFTokens`: correctness and polynomial-time
  computability of quantifier-free evaluation.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

section QuantifierFree

variable {L : Language.{0, 0}}

/-- Predicate asserting that a positive equality-free formula contains no quantifiers. -/
@[expose] def PEFFormula.IsQF : PEFFormula L → Prop
  | .rel _ _ => True
  | .and φ ψ => φ.IsQF ∧ ψ.IsQF
  | .or φ ψ => φ.IsQF ∧ ψ.IsQF
  | .all _ _ => False
  | .ex _ _ => False

theorem PEFFormula.isQF_rename (f : ℕ → ℕ) :
    ∀ {φ : PEFFormula L}, φ.IsQF → (φ.rename f).IsQF
  | .rel _ _, _ => trivial
  | .and _ _, ⟨h₁, h₂⟩ => ⟨isQF_rename f h₁, isQF_rename f h₂⟩
  | .or _ _, ⟨h₁, h₂⟩ => ⟨isQF_rename f h₁, isQF_rename f h₂⟩
  | .all _ _, h => False.elim h
  | .ex _ _, h => False.elim h

/-- Semantic Boolean evaluation of a quantifier-free formula given a Boolean oracle on atoms. -/
@[expose] def PEFFormula.evalQF (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool) :
    PEFFormula L → Bool
  | .rel r args => evalAtom (v.index ⟨_, r⟩) (List.ofFn args)
  | .and φ ψ => φ.evalQF v evalAtom && ψ.evalQF v evalAtom
  | .or φ ψ => φ.evalQF v evalAtom || ψ.evalQF v evalAtom
  | .all _ _ => false
  | .ex _ _ => false

@[simp] theorem PEFFormula.evalQF_rel (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool)
    {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    (PEFFormula.rel r args).evalQF v evalAtom = evalAtom (v.index ⟨_, r⟩) (List.ofFn args) := rfl
@[simp] theorem PEFFormula.evalQF_and (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool)
    (φ ψ : PEFFormula L) :
    (φ.and ψ).evalQF v evalAtom = (φ.evalQF v evalAtom && ψ.evalQF v evalAtom) := rfl
@[simp] theorem PEFFormula.evalQF_or (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool)
    (φ ψ : PEFFormula L) :
    (φ.or ψ).evalQF v evalAtom = (φ.evalQF v evalAtom || ψ.evalQF v evalAtom) := rfl
@[simp] theorem PEFFormula.evalQF_all (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool)
    (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.all x φ).evalQF v evalAtom = false := rfl
@[simp] theorem PEFFormula.evalQF_ex (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool)
    (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.ex x φ).evalQF v evalAtom = false := rfl

theorem PEFFormula.evalQF_eq_true_iff {B : Type*} [L.Structure B] (v : Vocabulary L)
    (evalAtom : ℕ → List ℕ → Bool) {ρ : ℕ → B}
    (hatom : ∀ {n} (r : L.Relations n) (args : Fin n → ℕ),
      evalAtom (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
        Structure.RelMap r (fun i => ρ (args i))) :
    ∀ {φ : PEFFormula L}, φ.IsQF → (φ.evalQF v evalAtom = true ↔ φ.Realize B ρ)
  | .rel r args, _ => hatom r args
  | .and φ ψ, ⟨h₁, h₂⟩ => by
    simp only [evalQF, Bool.and_eq_true, Realize]
    exact and_congr (evalQF_eq_true_iff v evalAtom hatom h₁)
      (evalQF_eq_true_iff v evalAtom hatom h₂)
  | .or φ ψ, ⟨h₁, h₂⟩ => by
    simp only [evalQF, Bool.or_eq_true, Realize]
    exact or_congr (evalQF_eq_true_iff v evalAtom hatom h₁)
      (evalQF_eq_true_iff v evalAtom hatom h₂)
  | .all _ _, h => False.elim h
  | .ex _ _, h => False.elim h

/-- One step of reverse-fold Polish evaluation of a quantifier-free token list. -/
@[expose] def evalQFStep (evalAtom : ℕ → List ℕ → Bool) (st : List Bool) (t : PEFToken) :
    List Bool :=
  match t.1 with
  | .rel => evalAtom t.2.1 t.2.2 :: st
  | .and =>
    match st with
    | a :: b :: rest => (a && b) :: rest
    | _ => st
  | .or =>
    match st with
    | a :: b :: rest => (a || b) :: rest
    | _ => st
  | .all | .ex => st

/-- Reverse-fold evaluator for a quantifier-free prefix-order token list. -/
@[expose] def evalQFTokens (evalAtom : ℕ → List ℕ → Bool) (toks : List PEFToken) : Bool :=
  (toks.reverse.foldl (evalQFStep evalAtom) []).headD false

private theorem foldl_evalQFStep_tokens (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool) :
    ∀ {φ : PEFFormula L}, φ.IsQF → ∀ st : List Bool,
      (φ.tokens v).reverse.foldl (evalQFStep evalAtom) st = φ.evalQF v evalAtom :: st
  | .rel r args, _, st => by
    simp [PEFFormula.evalQF, evalQFStep]
  | .and φ ψ, ⟨h₁, h₂⟩, st => by
    simp only [PEFFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [foldl_evalQFStep_tokens v evalAtom h₂ st,
      foldl_evalQFStep_tokens v evalAtom h₁ (ψ.evalQF v evalAtom :: st)]
    rfl
  | .or φ ψ, ⟨h₁, h₂⟩, st => by
    simp only [PEFFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [foldl_evalQFStep_tokens v evalAtom h₂ st,
      foldl_evalQFStep_tokens v evalAtom h₁ (ψ.evalQF v evalAtom :: st)]
    rfl
  | .all _ _, h, _ => False.elim h
  | .ex _ _, h, _ => False.elim h

theorem evalQFTokens_tokens (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool)
    {φ : PEFFormula L} (hqf : φ.IsQF) :
    evalQFTokens evalAtom (φ.tokens v) = φ.evalQF v evalAtom := by
  rw [evalQFTokens, foldl_evalQFStep_tokens v evalAtom hqf ([] : List Bool)]
  rfl

theorem evalQFTokens_eq_true_iff {B : Type*} [L.Structure B] (v : Vocabulary L)
    (evalAtom : ℕ → List ℕ → Bool) {ρ : ℕ → B}
    (hatom : ∀ {n} (r : L.Relations n) (args : Fin n → ℕ),
      evalAtom (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
        Structure.RelMap r (fun i => ρ (args i)))
    {φ : PEFFormula L} (hqf : φ.IsQF) :
    evalQFTokens evalAtom (φ.tokens v) = true ↔ φ.Realize B ρ := by
  rw [evalQFTokens_tokens v evalAtom hqf]
  exact φ.evalQF_eq_true_iff v evalAtom hatom hqf

end QuantifierFree

section PrenexSemantics

variable {L : Language.{0, 0}}

private theorem applyPrefix_append' (qs₁ qs₂ : List (QKind × ℕ)) (φ : PEFFormula L) :
    applyPrefix (qs₁ ++ qs₂) φ = applyPrefix qs₁ (applyPrefix qs₂ φ) := by
  induction qs₁ with
  | nil => rfl
  | cons q qs₁ ih =>
    rcases q with ⟨_ | _, x⟩ <;> simp [ih]

private theorem realize_applyPrefix_iff' {B : Type*} [L.Structure B]
    (qs : List (QKind × ℕ)) {φ ψ : PEFFormula L}
    (h : ∀ ρ : ℕ → B, φ.Realize B ρ ↔ ψ.Realize B ρ) :
    ∀ ρ : ℕ → B, (applyPrefix qs φ).Realize B ρ ↔ (applyPrefix qs ψ).Realize B ρ := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    intro ρ
    rcases q with ⟨_ | _, x⟩
    · exact forall_congr' fun a => ih (Function.update ρ x a)
    · exact exists_congr fun a => ih (Function.update ρ x a)

/-- Pull a prefix `qs` out of the right conjunct when no bound variable of `qs` is free in `φ`. -/
theorem realize_applyPrefix_and_right_of_disjoint {B : Type*} [Nonempty B] [L.Structure B] :
    ∀ {qs : List (QKind × ℕ)} {φ ψ : PEFFormula L} {ρ : ℕ → B},
      (∀ q ∈ qs, q.2 ∉ φ.freeVars) →
      ((applyPrefix qs (φ.and ψ)).Realize B ρ ↔
        φ.Realize B ρ ∧ (applyPrefix qs ψ).Realize B ρ)
  | [], _, _, _, _ => Iff.rfl
  | (q, x) :: qs, φ, ψ, ρ, hdisj => by
    have hx : x ∉ φ.freeVars := hdisj (q, x) List.mem_cons_self
    have hrest : ∀ q' ∈ qs, q'.2 ∉ φ.freeVars :=
      fun q' hq' => hdisj q' (List.mem_cons_of_mem _ hq')
    cases q with
    | all =>
      simp only [applyPrefix_cons_all, PEFFormula.realize_all]
      have hupd (a : B) : φ.Realize B (Function.update ρ x a) ↔ φ.Realize B ρ :=
        φ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · intro h
        refine ⟨?_, fun a => ((realize_applyPrefix_and_right_of_disjoint hrest).mp (h a)).2⟩
        obtain ⟨a₀⟩ := ‹Nonempty B›
        exact (hupd a₀).mp ((realize_applyPrefix_and_right_of_disjoint hrest).mp (h a₀)).1
      · rintro ⟨hφ, hψ⟩ a
        exact (realize_applyPrefix_and_right_of_disjoint hrest).mpr ⟨(hupd a).mpr hφ, hψ a⟩
    | ex =>
      simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
      have hupd (a : B) : φ.Realize B (Function.update ρ x a) ↔ φ.Realize B ρ :=
        φ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · rintro ⟨a, ha⟩
        have h := (realize_applyPrefix_and_right_of_disjoint hrest).mp ha
        exact ⟨(hupd a).mp h.1, a, h.2⟩
      · rintro ⟨hφ, a, hψ⟩
        exact ⟨a, (realize_applyPrefix_and_right_of_disjoint hrest).mpr ⟨(hupd a).mpr hφ, hψ⟩⟩

/-- Pull a prefix `qs` out of the left conjunct when no bound variable of `qs` is free in `ψ`. -/
theorem realize_applyPrefix_and_left_of_disjoint {B : Type*} [Nonempty B] [L.Structure B] :
    ∀ {qs : List (QKind × ℕ)} {φ ψ : PEFFormula L} {ρ : ℕ → B},
      (∀ q ∈ qs, q.2 ∉ ψ.freeVars) →
      ((applyPrefix qs (φ.and ψ)).Realize B ρ ↔
        (applyPrefix qs φ).Realize B ρ ∧ ψ.Realize B ρ)
  | [], _, _, _, _ => Iff.rfl
  | (q, x) :: qs, φ, ψ, ρ, hdisj => by
    have hx : x ∉ ψ.freeVars := hdisj (q, x) List.mem_cons_self
    have hrest : ∀ q' ∈ qs, q'.2 ∉ ψ.freeVars :=
      fun q' hq' => hdisj q' (List.mem_cons_of_mem _ hq')
    cases q with
    | all =>
      simp only [applyPrefix_cons_all, PEFFormula.realize_all]
      have hupd (a : B) : ψ.Realize B (Function.update ρ x a) ↔ ψ.Realize B ρ :=
        ψ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · intro h
        refine ⟨fun a => ((realize_applyPrefix_and_left_of_disjoint hrest).mp (h a)).1, ?_⟩
        obtain ⟨a₀⟩ := ‹Nonempty B›
        exact (hupd a₀).mp ((realize_applyPrefix_and_left_of_disjoint hrest).mp (h a₀)).2
      · rintro ⟨hφ, hψ⟩ a
        exact (realize_applyPrefix_and_left_of_disjoint hrest).mpr ⟨hφ a, (hupd a).mpr hψ⟩
    | ex =>
      simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
      have hupd (a : B) : ψ.Realize B (Function.update ρ x a) ↔ ψ.Realize B ρ :=
        ψ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · rintro ⟨a, ha⟩
        have h := (realize_applyPrefix_and_left_of_disjoint hrest).mp ha
        exact ⟨⟨a, h.1⟩, (hupd a).mp h.2⟩
      · rintro ⟨⟨a, hφ⟩, hψ⟩
        exact ⟨a, (realize_applyPrefix_and_left_of_disjoint hrest).mpr ⟨hφ, (hupd a).mpr hψ⟩⟩

/-- Pull a prefix `qs` out of the right disjunct when no bound variable of `qs` is free in `φ`. -/
theorem realize_applyPrefix_or_right_of_disjoint {B : Type*} [Nonempty B] [L.Structure B] :
    ∀ {qs : List (QKind × ℕ)} {φ ψ : PEFFormula L} {ρ : ℕ → B},
      (∀ q ∈ qs, q.2 ∉ φ.freeVars) →
      ((applyPrefix qs (φ.or ψ)).Realize B ρ ↔
        φ.Realize B ρ ∨ (applyPrefix qs ψ).Realize B ρ)
  | [], _, _, _, _ => Iff.rfl
  | (q, x) :: qs, φ, ψ, ρ, hdisj => by
    have hx : x ∉ φ.freeVars := hdisj (q, x) List.mem_cons_self
    have hrest : ∀ q' ∈ qs, q'.2 ∉ φ.freeVars :=
      fun q' hq' => hdisj q' (List.mem_cons_of_mem _ hq')
    cases q with
    | all =>
      simp only [applyPrefix_cons_all, PEFFormula.realize_all]
      have hupd (a : B) : φ.Realize B (Function.update ρ x a) ↔ φ.Realize B ρ :=
        φ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · intro h
        by_cases hφ : φ.Realize B ρ
        · exact Or.inl hφ
        · refine Or.inr fun a => ?_
          rcases (realize_applyPrefix_or_right_of_disjoint hrest).mp (h a) with ha | hb
          · exact absurd ((hupd a).mp ha) hφ
          · exact hb
      · rintro (hφ | hψ) a
        · exact (realize_applyPrefix_or_right_of_disjoint hrest).mpr (Or.inl ((hupd a).mpr hφ))
        · exact (realize_applyPrefix_or_right_of_disjoint hrest).mpr (Or.inr (hψ a))
    | ex =>
      simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
      have hupd (a : B) : φ.Realize B (Function.update ρ x a) ↔ φ.Realize B ρ :=
        φ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · rintro ⟨a, ha⟩
        rcases (realize_applyPrefix_or_right_of_disjoint hrest).mp ha with h1 | h2
        · exact Or.inl ((hupd a).mp h1)
        · exact Or.inr ⟨a, h2⟩
      · rintro (hφ | ⟨a, hψ⟩)
        · obtain ⟨a₀⟩ := ‹Nonempty B›
          exact ⟨a₀, (realize_applyPrefix_or_right_of_disjoint hrest).mpr
            (Or.inl ((hupd a₀).mpr hφ))⟩
        · exact ⟨a, (realize_applyPrefix_or_right_of_disjoint hrest).mpr (Or.inr hψ)⟩

/-- Pull a prefix `qs` out of the left disjunct when no bound variable of `qs` is free in `ψ`. -/
theorem realize_applyPrefix_or_left_of_disjoint {B : Type*} [Nonempty B] [L.Structure B] :
    ∀ {qs : List (QKind × ℕ)} {φ ψ : PEFFormula L} {ρ : ℕ → B},
      (∀ q ∈ qs, q.2 ∉ ψ.freeVars) →
      ((applyPrefix qs (φ.or ψ)).Realize B ρ ↔
        (applyPrefix qs φ).Realize B ρ ∨ ψ.Realize B ρ)
  | [], _, _, _, _ => Iff.rfl
  | (q, x) :: qs, φ, ψ, ρ, hdisj => by
    have hx : x ∉ ψ.freeVars := hdisj (q, x) List.mem_cons_self
    have hrest : ∀ q' ∈ qs, q'.2 ∉ ψ.freeVars :=
      fun q' hq' => hdisj q' (List.mem_cons_of_mem _ hq')
    cases q with
    | all =>
      simp only [applyPrefix_cons_all, PEFFormula.realize_all]
      have hupd (a : B) : ψ.Realize B (Function.update ρ x a) ↔ ψ.Realize B ρ :=
        ψ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · intro h
        by_cases hψ : ψ.Realize B ρ
        · exact Or.inr hψ
        · refine Or.inl fun a => ?_
          rcases (realize_applyPrefix_or_left_of_disjoint hrest).mp (h a) with ha | hb
          · exact ha
          · exact absurd ((hupd a).mp hb) hψ
      · rintro (hφ | hψ) a
        · exact (realize_applyPrefix_or_left_of_disjoint hrest).mpr (Or.inl (hφ a))
        · exact (realize_applyPrefix_or_left_of_disjoint hrest).mpr (Or.inr ((hupd a).mpr hψ))
    | ex =>
      simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
      have hupd (a : B) : ψ.Realize B (Function.update ρ x a) ↔ ψ.Realize B ρ :=
        ψ.realize_congr fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
      constructor
      · rintro ⟨a, ha⟩
        rcases (realize_applyPrefix_or_left_of_disjoint hrest).mp ha with h1 | h2
        · exact Or.inl ⟨a, h1⟩
        · exact Or.inr ((hupd a).mp h2)
      · rintro (⟨a, hφ⟩ | hψ)
        · exact ⟨a, (realize_applyPrefix_or_left_of_disjoint hrest).mpr (Or.inl hφ)⟩
        · obtain ⟨a₀⟩ := ‹Nonempty B›
          exact ⟨a₀, (realize_applyPrefix_or_left_of_disjoint hrest).mpr
            (Or.inr ((hupd a₀).mpr hψ))⟩

/-- Look up variable `x` in an association list `env`, defaulting to `x` if unbound. -/
@[expose] def lookupEnv (env : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  ((env.find? fun p => decide (p.1 = x)).getD (x, x)).2

theorem lookupEnv_cons_self (env : List (ℕ × ℕ)) (x y : ℕ) :
    lookupEnv ((x, y) :: env) x = y := by
  simp [lookupEnv]

theorem lookupEnv_cons_ne (env : List (ℕ × ℕ)) {x z : ℕ} (y : ℕ) (hne : z ≠ x) :
    lookupEnv ((x, y) :: env) z = lookupEnv env z := by
  have h : x ≠ z := hne.symm
  simp [lookupEnv, h]

/-- Recursive capture-free prenex normal form allocating fresh bound indices `next, next+1, ...`.
Returns `(quantifierKinds, matrix, nextFresh)`. -/
@[expose] def prenexAux (env : List (ℕ × ℕ)) (next : ℕ) :
    PEFFormula L → List QKind × PEFFormula L × ℕ
  | .rel r args => ([], .rel r (fun i => lookupEnv env (args i)), next)
  | .and φ ψ =>
    let r₁ := prenexAux env next φ
    let r₂ := prenexAux env r₁.2.2 ψ
    (r₁.1 ++ r₂.1, r₁.2.1.and r₂.2.1, r₂.2.2)
  | .or φ ψ =>
    let r₁ := prenexAux env next φ
    let r₂ := prenexAux env r₁.2.2 ψ
    (r₁.1 ++ r₂.1, r₁.2.1.or r₂.2.1, r₂.2.2)
  | .all x φ =>
    let r := prenexAux ((x, next) :: env) (next + 1) φ
    (.all :: r.1, r.2.1, r.2.2)
  | .ex x φ =>
    let r := prenexAux ((x, next) :: env) (next + 1) φ
    (.ex :: r.1, r.2.1, r.2.2)

private theorem prenexAux_spec (env : List (ℕ × ℕ)) (next : ℕ) :
    ∀ φ : PEFFormula L,
      let r := prenexAux env next φ
      r.2.2 = next + r.1.length ∧
        r.1.length ≤ φ.size ∧
        r.2.1.IsQF ∧
        ∀ y ∈ r.2.1.freeVars,
          (∃ x ∈ φ.freeVars, y = lookupEnv env x) ∨ (next ≤ y ∧ y < r.2.2)
  | .rel r args => by
    refine ⟨by simp [prenexAux], by simp [prenexAux], trivial, ?_⟩
    intro y hy
    simp only [prenexAux, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    exact Or.inl ⟨args i, by simp, rfl⟩
  | .and φ ψ => by
    have ih₁ := prenexAux_spec env next φ
    have ih₂ := prenexAux_spec env (prenexAux env next φ).2.2 ψ
    refine ⟨?_, ?_, ⟨ih₁.2.2.1, ih₂.2.2.1⟩, ?_⟩
    · simp only [prenexAux, List.length_append]
      omega
    · simp only [prenexAux, List.length_append, PEFFormula.size_and]
      omega
    · intro y hy
      simp only [prenexAux, PEFFormula.freeVars_and, Finset.mem_union] at hy ⊢
      rcases hy with hy₁ | hy₂
      · rcases ih₁.2.2.2 y hy₁ with ⟨x, hx, rfl⟩ | ⟨hlo, hhi⟩
        · exact Or.inl ⟨x, Or.inl hx, rfl⟩
        · exact Or.inr ⟨hlo, by omega⟩
      · rcases ih₂.2.2.2 y hy₂ with ⟨x, hx, rfl⟩ | ⟨hlo, hhi⟩
        · exact Or.inl ⟨x, Or.inr hx, rfl⟩
        · exact Or.inr ⟨by omega, hhi⟩
  | .or φ ψ => by
    have ih₁ := prenexAux_spec env next φ
    have ih₂ := prenexAux_spec env (prenexAux env next φ).2.2 ψ
    refine ⟨?_, ?_, ⟨ih₁.2.2.1, ih₂.2.2.1⟩, ?_⟩
    · simp only [prenexAux, List.length_append]
      omega
    · simp only [prenexAux, List.length_append, PEFFormula.size_or]
      omega
    · intro y hy
      simp only [prenexAux, PEFFormula.freeVars_or, Finset.mem_union] at hy ⊢
      rcases hy with hy₁ | hy₂
      · rcases ih₁.2.2.2 y hy₁ with ⟨x, hx, rfl⟩ | ⟨hlo, hhi⟩
        · exact Or.inl ⟨x, Or.inl hx, rfl⟩
        · exact Or.inr ⟨hlo, by omega⟩
      · rcases ih₂.2.2.2 y hy₂ with ⟨x, hx, rfl⟩ | ⟨hlo, hhi⟩
        · exact Or.inl ⟨x, Or.inr hx, rfl⟩
        · exact Or.inr ⟨by omega, hhi⟩
  | .all x φ => by
    have ih := prenexAux_spec ((x, next) :: env) (next + 1) φ
    refine ⟨?_, ?_, ih.2.2.1, ?_⟩
    · simp only [prenexAux, List.length_cons]
      omega
    · simp only [prenexAux, List.length_cons, PEFFormula.size_all]
      omega
    · intro y hy
      simp only [prenexAux]
      rcases ih.2.2.2 y hy with ⟨z, hz, rfl⟩ | ⟨hlo, hhi⟩
      · by_cases hzx : z = x
        · subst hzx
          rw [lookupEnv_cons_self]
          exact Or.inr ⟨le_rfl, by omega⟩
        · rw [lookupEnv_cons_ne env next hzx]
          exact Or.inl ⟨z, by simp [hzx, hz], rfl⟩
      · exact Or.inr ⟨by omega, hhi⟩
  | .ex x φ => by
    have ih := prenexAux_spec ((x, next) :: env) (next + 1) φ
    refine ⟨?_, ?_, ih.2.2.1, ?_⟩
    · simp only [prenexAux, List.length_cons]
      omega
    · simp only [prenexAux, List.length_cons, PEFFormula.size_ex]
      omega
    · intro y hy
      simp only [prenexAux]
      rcases ih.2.2.2 y hy with ⟨z, hz, rfl⟩ | ⟨hlo, hhi⟩
      · by_cases hzx : z = x
        · subst hzx
          rw [lookupEnv_cons_self]
          exact Or.inr ⟨le_rfl, by omega⟩
        · rw [lookupEnv_cons_ne env next hzx]
          exact Or.inl ⟨z, by simp [hzx, hz], rfl⟩
      · exact Or.inr ⟨by omega, hhi⟩

private theorem freeVars_applyPrefix_subset (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    ∀ x ∈ (applyPrefix qs φ).freeVars, x ∈ φ.freeVars ∧ x ∉ qs.map Prod.snd := by
  induction qs with
  | nil => intro x hx; exact ⟨hx, by simp⟩
  | cons q qs ih =>
    intro x hx
    cases q with
    | mk k v =>
      cases k <;> simp only [applyPrefix_cons_all, applyPrefix_cons_ex, PEFFormula.freeVars_all,
        PEFFormula.freeVars_ex, Finset.mem_erase] at hx
      · obtain ⟨hxv, hmem⟩ := hx
        obtain ⟨h1, h2⟩ := ih x hmem
        exact ⟨h1, by simp [hxv, h2]⟩
      · obtain ⟨hxv, hmem⟩ := hx
        obtain ⟨h1, h2⟩ := ih x hmem
        exact ⟨h1, by simp [hxv, h2]⟩

private theorem realize_prenexAux {B : Type*} [Nonempty B] [L.Structure B] :
    ∀ (φ : PEFFormula L) (env : List (ℕ × ℕ)) (next : ℕ) (ρ_orig ρ_new : ℕ → B),
      (∀ x ∈ φ.freeVars, lookupEnv env x < next) →
      (∀ x ∈ φ.freeVars, ρ_new (lookupEnv env x) = ρ_orig x) →
      ((applyPrefix ((prenexAux env next φ).1.zipIdx next) (prenexAux env next φ).2.1).Realize B
        ρ_new ↔ φ.Realize B ρ_orig)
  | .rel r args, env, next, ρ_orig, ρ_new, _, hagree => by
    simp only [prenexAux, List.zipIdx_nil, applyPrefix, PEFFormula.Realize]
    have hfun : (fun i => ρ_new (lookupEnv env (args i))) = (fun i => ρ_orig (args i)) := by
      funext i
      exact hagree (args i) (by simp)
    rw [hfun]
  | .and φ ψ, env, next, ρ_orig, ρ_new, hlt, hagree => by
    have hs₁ := prenexAux_spec env next φ
    have hs₂ := prenexAux_spec env (prenexAux env next φ).2.2 ψ
    have hzip : ((prenexAux env next φ).1 ++ (prenexAux env (prenexAux env next φ).2.2 ψ).1).zipIdx
        next = (prenexAux env next φ).1.zipIdx next ++
        (prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx (prenexAux env next φ).2.2 := by
      rw [List.zipIdx_append, ← hs₁.1]
    change (applyPrefix
      (((prenexAux env next φ).1 ++ (prenexAux env (prenexAux env next φ).2.2 ψ).1).zipIdx next)
      ((prenexAux env next φ).2.1.and (prenexAux env (prenexAux env next φ).2.2 ψ).2.1)).Realize B
        ρ_new ↔ φ.Realize B ρ_orig ∧ ψ.Realize B ρ_orig
    rw [hzip, applyPrefix_append']
    have hdisj₂ : ∀ q ∈ (prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
        (prenexAux env next φ).2.2, q.2 ∉ (prenexAux env next φ).2.1.freeVars := by
      intro q hq hmem
      have hqm := List.mem_zipIdx hq
      rcases hs₁.2.2.2 q.2 hmem with ⟨x, hx, heq⟩ | ⟨_, hhi⟩
      · have := hlt x (by simp [hx])
        omega
      · omega
    have hdisj₁ : ∀ q ∈ (prenexAux env next φ).1.zipIdx next,
        q.2 ∉ (applyPrefix ((prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
          (prenexAux env next φ).2.2)
          (prenexAux env (prenexAux env next φ).2.2 ψ).2.1).freeVars := by
      intro q hq hmem
      have hqm := List.mem_zipIdx hq
      have hf := (freeVars_applyPrefix_subset _ _ q.2 hmem).1
      rcases hs₂.2.2.2 q.2 hf with ⟨x, hx, heq⟩ | ⟨hlo, _⟩
      · have := hlt x (by simp [hx])
        omega
      · omega
    have hstep1 := realize_applyPrefix_iff' ((prenexAux env next φ).1.zipIdx next)
      (φ := applyPrefix ((prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
        (prenexAux env next φ).2.2)
        ((prenexAux env next φ).2.1.and (prenexAux env (prenexAux env next φ).2.2 ψ).2.1))
      (ψ := (prenexAux env next φ).2.1.and
        (applyPrefix ((prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
          (prenexAux env next φ).2.2)
          (prenexAux env (prenexAux env next φ).2.2 ψ).2.1))
      (fun ρ' => realize_applyPrefix_and_right_of_disjoint hdisj₂) ρ_new
    rw [hstep1, realize_applyPrefix_and_left_of_disjoint hdisj₁]
    have ih₁ := realize_prenexAux φ env next ρ_orig ρ_new
      (fun x hx => hlt x (by simp [hx]))
      (fun x hx => hagree x (by simp [hx]))
    have ih₂ := realize_prenexAux ψ env (prenexAux env next φ).2.2 ρ_orig ρ_new
      (fun x hx => by have := hlt x (by simp [hx]); omega)
      (fun x hx => hagree x (by simp [hx]))
    exact and_congr ih₁ ih₂
  | .or φ ψ, env, next, ρ_orig, ρ_new, hlt, hagree => by
    have hs₁ := prenexAux_spec env next φ
    have hs₂ := prenexAux_spec env (prenexAux env next φ).2.2 ψ
    have hzip : ((prenexAux env next φ).1 ++ (prenexAux env (prenexAux env next φ).2.2 ψ).1).zipIdx
        next = (prenexAux env next φ).1.zipIdx next ++
        (prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx (prenexAux env next φ).2.2 := by
      rw [List.zipIdx_append, ← hs₁.1]
    change (applyPrefix
      (((prenexAux env next φ).1 ++ (prenexAux env (prenexAux env next φ).2.2 ψ).1).zipIdx next)
      ((prenexAux env next φ).2.1.or (prenexAux env (prenexAux env next φ).2.2 ψ).2.1)).Realize B
        ρ_new ↔ φ.Realize B ρ_orig ∨ ψ.Realize B ρ_orig
    rw [hzip, applyPrefix_append']
    have hdisj₂ : ∀ q ∈ (prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
        (prenexAux env next φ).2.2, q.2 ∉ (prenexAux env next φ).2.1.freeVars := by
      intro q hq hmem
      have hqm := List.mem_zipIdx hq
      rcases hs₁.2.2.2 q.2 hmem with ⟨x, hx, heq⟩ | ⟨_, hhi⟩
      · have := hlt x (by simp [hx])
        omega
      · omega
    have hdisj₁ : ∀ q ∈ (prenexAux env next φ).1.zipIdx next,
        q.2 ∉ (applyPrefix ((prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
          (prenexAux env next φ).2.2)
          (prenexAux env (prenexAux env next φ).2.2 ψ).2.1).freeVars := by
      intro q hq hmem
      have hqm := List.mem_zipIdx hq
      have hf := (freeVars_applyPrefix_subset _ _ q.2 hmem).1
      rcases hs₂.2.2.2 q.2 hf with ⟨x, hx, heq⟩ | ⟨hlo, _⟩
      · have := hlt x (by simp [hx])
        omega
      · omega
    have hstep1 := realize_applyPrefix_iff' ((prenexAux env next φ).1.zipIdx next)
      (φ := applyPrefix ((prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
        (prenexAux env next φ).2.2)
        ((prenexAux env next φ).2.1.or (prenexAux env (prenexAux env next φ).2.2 ψ).2.1))
      (ψ := (prenexAux env next φ).2.1.or
        (applyPrefix ((prenexAux env (prenexAux env next φ).2.2 ψ).1.zipIdx
          (prenexAux env next φ).2.2)
          (prenexAux env (prenexAux env next φ).2.2 ψ).2.1))
      (fun ρ' => realize_applyPrefix_or_right_of_disjoint hdisj₂) ρ_new
    rw [hstep1, realize_applyPrefix_or_left_of_disjoint hdisj₁]
    have ih₁ := realize_prenexAux φ env next ρ_orig ρ_new
      (fun x hx => hlt x (by simp [hx]))
      (fun x hx => hagree x (by simp [hx]))
    have ih₂ := realize_prenexAux ψ env (prenexAux env next φ).2.2 ρ_orig ρ_new
      (fun x hx => by have := hlt x (by simp [hx]); omega)
      (fun x hx => hagree x (by simp [hx]))
    exact or_congr ih₁ ih₂
  | .all x φ, env, next, ρ_orig, ρ_new, hlt, hagree => by
    simp only [prenexAux, List.zipIdx_cons, applyPrefix_cons_all, PEFFormula.realize_all]
    refine forall_congr' fun a => ?_
    apply realize_prenexAux φ ((x, next) :: env) (next + 1)
      (Function.update ρ_orig x a) (Function.update ρ_new next a)
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; rw [lookupEnv_cons_self]; omega
      · rw [lookupEnv_cons_ne env next hyx]
        have := hlt y (by simp [hyx, hy])
        omega
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [lookupEnv_cons_self]
      · rw [lookupEnv_cons_ne env next hyx]
        have hlt' : lookupEnv env y < next := hlt y (by simp [hyx, hy])
        rw [Function.update_of_ne (by omega), Function.update_of_ne hyx]
        exact hagree y (by simp [hyx, hy])
  | .ex x φ, env, next, ρ_orig, ρ_new, hlt, hagree => by
    simp only [prenexAux, List.zipIdx_cons, applyPrefix_cons_ex, PEFFormula.realize_ex]
    refine exists_congr fun a => ?_
    apply realize_prenexAux φ ((x, next) :: env) (next + 1)
      (Function.update ρ_orig x a) (Function.update ρ_new next a)
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; rw [lookupEnv_cons_self]; omega
      · rw [lookupEnv_cons_ne env next hyx]
        have := hlt y (by simp [hyx, hy])
        omega
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [lookupEnv_cons_self]
      · rw [lookupEnv_cons_ne env next hyx]
        have hlt' : lookupEnv env y < next := hlt y (by simp [hyx, hy])
        rw [Function.update_of_ne (by omega), Function.update_of_ne hyx]
        exact hagree y (by simp [hyx, hy])

/-- List of quantifier kinds produced by converting `s` to prenex normal form (the `i`-th
quantifier binds variable `i`). -/
@[expose] def prenexKinds (s : PEFSentence L) : List QKind :=
  (prenexAux [] 0 s.formula).1

/-- Prenex quantifier prefix of `s` with distinct bound variables `0, 1, ..., q - 1`. -/
@[expose] def prenexPrefix (s : PEFSentence L) : List (QKind × ℕ) :=
  (prenexKinds s).zipIdx

@[simp] theorem prenexPrefix_length (s : PEFSentence L) :
    (prenexPrefix s).length = (prenexKinds s).length := by
  simp [prenexPrefix]

@[simp] theorem prenexPrefix_getElem (s : PEFSentence L) {i : ℕ}
    (hi : i < (prenexPrefix s).length) :
    (prenexPrefix s)[i]'hi = ((prenexKinds s)[i]'(by simpa [prenexPrefix] using hi), i) := by
  simp [prenexPrefix]

theorem mem_prenexPrefix_iff (s : PEFSentence L) (q : QKind) (i : ℕ) :
    (q, i) ∈ prenexPrefix s ↔
      ∃ hi : i < (prenexKinds s).length, (prenexKinds s)[i]'hi = q := by
  simp only [prenexPrefix, List.mem_iff_getElem, List.length_zipIdx, List.getElem_zipIdx,
    zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, hq, rfl⟩; exact ⟨hj, hq⟩
  · rintro ⟨hi, hq⟩; exact ⟨i, hi, hq, rfl⟩

/-- Quantifier-free matrix produced by converting `s` to prenex normal form. -/
@[expose] def prenexMatrix (s : PEFSentence L) : PEFFormula L :=
  (prenexAux [] 0 s.formula).2.1

theorem prenexMatrix_isQF (s : PEFSentence L) : (prenexMatrix s).IsQF :=
  (prenexAux_spec [] 0 s.formula).2.2.1

theorem prenexKinds_length_le (s : PEFSentence L) : (prenexKinds s).length ≤ s.formula.size :=
  (prenexAux_spec [] 0 s.formula).2.1

theorem prenexMatrix_freeVars_lt (s : PEFSentence L) :
    ∀ y ∈ (prenexMatrix s).freeVars, y < (prenexKinds s).length := by
  intro y hy
  have hs := prenexAux_spec [] 0 s.formula
  rcases hs.2.2.2 y hy with ⟨x, hx, _⟩ | ⟨_, hhi⟩
  · rw [s.closed] at hx; simp at hx
  · dsimp only [prenexKinds]; omega

theorem closed_prenex (s : PEFSentence L) :
    (applyPrefix (prenexPrefix s) (prenexMatrix s)).Closed := by
  rw [closed_applyPrefix_iff]
  intro y hy
  have hlt := prenexMatrix_freeVars_lt s y hy
  rw [prenexPrefix, List.mem_map]
  refine ⟨((prenexKinds s)[y]'hlt, y), ?_, rfl⟩
  have hzi : ((prenexKinds s).zipIdx)[y]'(by simp [hlt]) = ((prenexKinds s)[y]'hlt, y) := by
    simp
  rw [← hzi]
  exact List.getElem_mem _

/-- Semantic equivalence of `s` and its canonical prenex normal form on any nonempty structure. -/
theorem models_prenex_iff {B : Type*} [Nonempty B] [L.Structure B] (s : PEFSentence L) :
    s.Models B ↔ (applyPrefix (prenexPrefix s) (prenexMatrix s)).Models B := by
  constructor
  · intro h ρ
    exact (realize_prenexAux s.formula [] 0 ρ ρ (fun x hx => by rw [s.closed] at hx; simp at hx)
      (fun x hx => by rw [s.closed] at hx; simp at hx)).mpr (h ρ)
  · intro h ρ
    exact (realize_prenexAux s.formula [] 0 ρ ρ (fun x hx => by rw [s.closed] at hx; simp at hx)
      (fun x hx => by rw [s.closed] at hx; simp at hx)).mp (h ρ)

end PrenexSemantics

section PolyTimePrenex

variable {L : Language.{0, 0}} (v : Vocabulary L)

/-- Boolean encoding of a quantifier kind (`true = ∃`, `false = ∀`). -/
@[expose] def qkindToBool : QKind → Bool
  | .all => false
  | .ex => true

@[simp] theorem qkindToBool_all : qkindToBool .all = false := rfl
@[simp] theorem qkindToBool_ex : qkindToBool .ex = true := rfl

/-- Single-pass state for token-level prenex conversion:
`(nextVar, reversedQuantifierBools, reversedMatrixTokens, pendingEnvStack)`. -/
abbrev PrenexState : Type :=
  ℕ × List Bool × List PEFToken × List (List (ℕ × ℕ))

/-- Encoding of `PrenexState`. -/
abbrev encPrenexState : PrenexState ↪ List Bool :=
  encPair encNat (encPair (encList encBool)
    (encPair (encList encPEFToken) (encList (encList (encPair encNat encNat)))))

/-- One fold step of the token-level prenex algorithm. -/
@[expose] def prenexStep (st : PrenexState) (t : PEFToken) : PrenexState :=
  let next := st.1
  let qsRev := st.2.1
  let matRev := st.2.2.1
  let envStack := st.2.2.2
  let env := envStack.headD []
  let rest := envStack.tail
  if t.1 = .rel then
    (next, qsRev, (PEFKind.rel, t.2.1, t.2.2.map (lookupEnv env)) :: matRev, rest)
  else if t.1 = .and then
    (next, qsRev, (PEFKind.and, 0, []) :: matRev, env :: env :: rest)
  else if t.1 = .or then
    (next, qsRev, (PEFKind.or, 0, []) :: matRev, env :: env :: rest)
  else if t.1 = .all then
    (next + 1, false :: qsRev, matRev, ((t.2.1, next) :: env) :: rest)
  else
    (next + 1, true :: qsRev, matRev, ((t.2.1, next) :: env) :: rest)

private theorem foldl_prenexStep_tokens :
    ∀ (φ : PEFFormula L) (env : List (ℕ × ℕ)) (rest : List (List (ℕ × ℕ)))
      (next : ℕ) (qsRev : List Bool) (matRev : List PEFToken),
      let r := prenexAux env next φ
      (φ.tokens v).foldl prenexStep (next, qsRev, matRev, env :: rest) =
        (r.2.2, (r.1.map qkindToBool).reverse ++ qsRev,
          (r.2.1.tokens v).reverse ++ matRev, rest)
  | .rel r args, env, rest, next, qsRev, matRev => by
    simp [prenexStep, prenexAux, List.map_ofFn, Function.comp_def]
  | .and φ ψ, env, rest, next, qsRev, matRev => by
    simp only [PEFFormula.tokens_and, List.foldl_cons, prenexStep, reduceCtorEq, ↓reduceIte,
      List.headD_cons, List.tail_cons, List.foldl_append]
    have h₁ := foldl_prenexStep_tokens φ env (env :: rest) next qsRev
      ((PEFKind.and, 0, []) :: matRev)
    rw [h₁]
    set r₁ := prenexAux env next φ
    have h₂ := foldl_prenexStep_tokens ψ env rest r₁.2.2
      ((r₁.1.map qkindToBool).reverse ++ qsRev)
      ((r₁.2.1.tokens v).reverse ++ (PEFKind.and, 0, []) :: matRev)
    rw [h₂]
    simp [prenexAux, r₁, List.append_assoc]
  | .or φ ψ, env, rest, next, qsRev, matRev => by
    simp only [PEFFormula.tokens_or, List.foldl_cons, prenexStep, reduceCtorEq, ↓reduceIte,
      List.headD_cons, List.tail_cons, List.foldl_append]
    have h₁ := foldl_prenexStep_tokens φ env (env :: rest) next qsRev
      ((PEFKind.or, 0, []) :: matRev)
    rw [h₁]
    set r₁ := prenexAux env next φ
    have h₂ := foldl_prenexStep_tokens ψ env rest r₁.2.2
      ((r₁.1.map qkindToBool).reverse ++ qsRev)
      ((r₁.2.1.tokens v).reverse ++ (PEFKind.or, 0, []) :: matRev)
    rw [h₂]
    simp [prenexAux, r₁, List.append_assoc]
  | .all x φ, env, rest, next, qsRev, matRev => by
    simp only [PEFFormula.tokens_all, List.foldl_cons, prenexStep, reduceCtorEq, ↓reduceIte,
      List.headD_cons, List.tail_cons]
    have h := foldl_prenexStep_tokens φ ((x, next) :: env) rest (next + 1) (false :: qsRev) matRev
    rw [h]
    simp [prenexAux, qkindToBool, List.append_assoc]
  | .ex x φ, env, rest, next, qsRev, matRev => by
    simp only [PEFFormula.tokens_ex, List.foldl_cons, prenexStep, reduceCtorEq, ↓reduceIte,
      List.headD_cons, List.tail_cons]
    have h := foldl_prenexStep_tokens φ ((x, next) :: env) rest (next + 1) (true :: qsRev) matRev
    rw [h]
    simp [prenexAux, qkindToBool, List.append_assoc]

private theorem polyTime_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext hfg
  rwa [← heq]

private theorem computableInPolyTime_lookupEnv :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupEnv p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupEnv
  set encE := encList (encPair encNat encNat)
  set encIn := encPair encE encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? fun q => decide (q.1 = p.2))
      encIn (encOption (encPair encNat encNat)) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst encE encNat) ?_
    have h1 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encIn _)
    have h2 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
        (encPair encIn (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.snd encE encNat).comp (ComputableInPolyTime.fst encIn _)
    exact ComputableInPolyTime.decide_eq' h1 h2
  have hdef : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (p.2, p.2))
      encIn (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encE encNat).prod (ComputableInPolyTime.snd encE encNat)
  have hget : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (p.1.find? fun q => decide (q.1 = p.2)).getD (p.2, p.2))
      encIn (encPair encNat encNat) :=
    ComputableInPolyTime.optionGetDWithInput hfind hdef
  exact (ComputableInPolyTime.snd encNat encNat).comp hget

private def prenexStepRel (p : PrenexState × PEFToken) : PrenexState :=
  (p.1.1, p.1.2.1,
    (PEFKind.rel, p.2.2.1, p.2.2.2.map (lookupEnv (p.1.2.2.2.headD []))) :: p.1.2.2.1,
    p.1.2.2.2.tail)

private def prenexStepBin (k : PEFKind) (p : PrenexState × PEFToken) : PrenexState :=
  (p.1.1, p.1.2.1, (k, 0, []) :: p.1.2.2.1,
    p.1.2.2.2.headD [] :: p.1.2.2.2.headD [] :: p.1.2.2.2.tail)

private def prenexStepQuant (isEx : Bool) (p : PrenexState × PEFToken) : PrenexState :=
  (p.1.1 + 1, isEx :: p.1.2.1, p.1.2.2.1,
    ((p.2.2.1, p.1.1) :: p.1.2.2.2.headD []) :: p.1.2.2.2.tail)

private theorem computableInPolyTime_prenexStep_fields :
    let encEnv := encList (encPair encNat encNat)
    let encIn := encPair encPrenexState encPEFToken
    ComputableInPolyTime (fun p : PrenexState × PEFToken => p.1.1) encIn encNat ∧
    ComputableInPolyTime (fun p : PrenexState × PEFToken => p.1.2.1) encIn (encList encBool) ∧
    ComputableInPolyTime (fun p : PrenexState × PEFToken => p.1.2.2.1) encIn
      (encList encPEFToken) ∧
    ComputableInPolyTime (fun p : PrenexState × PEFToken => p.1.2.2.2.headD []) encIn encEnv ∧
    ComputableInPolyTime (fun p : PrenexState × PEFToken => p.1.2.2.2.tail) encIn
      (encList encEnv) := by
  set encEnv := encList (encPair encNat encNat)
  have hst := ComputableInPolyTime.fst encPrenexState encPEFToken
  have hnext := (ComputableInPolyTime.fst _ _).comp hst
  have hqs := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hst)
  have hmat := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hst))
  have hstack := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hst))
  have henv := (ComputableInPolyTime.headD (encA := encEnv) (encL := encList encEnv) []).comp hstack
  have hrest := (ComputableInPolyTime.listTail encEnv).comp hstack
  exact ⟨hnext, hqs, hmat, henv, hrest⟩

private theorem computableInPolyTime_prenexStepRel :
    ComputableInPolyTime prenexStepRel (encPair encPrenexState encPEFToken) encPrenexState := by
  set encIn := encPair encPrenexState encPEFToken
  obtain ⟨hnext, hqs, hmat, henv, hrest⟩ := computableInPolyTime_prenexStep_fields
  have htok := ComputableInPolyTime.snd encPrenexState encPEFToken
  have hpay := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htok)
  have hargs := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htok)
  have hmapArgs : ComputableInPolyTime
      (fun p : PrenexState × PEFToken => p.2.2.2.map (lookupEnv (p.1.2.2.2.headD [])))
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWith computableInPolyTime_lookupEnv henv hargs
  have hrelTok := (ComputableInPolyTime.const (encOut := encPEFKind) PEFKind.rel).prod
    (hpay.prod hmapArgs)
  exact polyTime_congr
    (hnext.prod (hqs.prod (((ComputableInPolyTime.cons encPEFToken).comp
      (hrelTok.prod hmat)).prod hrest)))
    fun _ => rfl

private theorem computableInPolyTime_prenexStepBin (k : PEFKind) :
    ComputableInPolyTime (prenexStepBin k) (encPair encPrenexState encPEFToken) encPrenexState := by
  set encEnv := encList (encPair encNat encNat)
  obtain ⟨hnext, hqs, hmat, henv, hrest⟩ := computableInPolyTime_prenexStep_fields
  have hdupStack := (ComputableInPolyTime.cons encEnv).comp
    (henv.prod ((ComputableInPolyTime.cons encEnv).comp (henv.prod hrest)))
  exact polyTime_congr
    (hnext.prod (hqs.prod
      (((ComputableInPolyTime.cons encPEFToken).comp
        ((ComputableInPolyTime.const (k, 0, [])).prod hmat)).prod hdupStack)))
    fun _ => rfl

private theorem computableInPolyTime_prenexStepQuant (isEx : Bool) :
    ComputableInPolyTime (prenexStepQuant isEx) (encPair encPrenexState encPEFToken)
      encPrenexState := by
  set encEnv := encList (encPair encNat encNat)
  obtain ⟨hnext, hqs, hmat, henv, hrest⟩ := computableInPolyTime_prenexStep_fields
  have htok := ComputableInPolyTime.snd encPrenexState encPEFToken
  have hpay := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htok)
  have hnext1 := ComputableInPolyTime.binary_add' hnext (ComputableInPolyTime.const 1)
  have hpushEnv := (ComputableInPolyTime.cons encEnv).comp
    (((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hpay.prod hnext).prod henv)).prod hrest)
  exact polyTime_congr
    (hnext1.prod (((ComputableInPolyTime.cons encBool).comp
      ((ComputableInPolyTime.const isEx).prod hqs)).prod (hmat.prod hpushEnv)))
    fun _ => rfl

private theorem computableInPolyTime_prenexStep :
    ComputableInPolyTime (fun p : PrenexState × PEFToken => prenexStep p.1 p.2)
      (encPair encPrenexState encPEFToken) encPrenexState := by
  have hkind : ComputableInPolyTime (fun p : PrenexState × PEFToken => p.2.1)
      (encPair encPrenexState encPEFToken) encPEFKind :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encPrenexState encPEFToken)
  have hcRel := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.rel)
  have hcAnd := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.and)
  have hcOr := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.or)
  have hcAll := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.all)
  have h1 := hcAll.ite (computableInPolyTime_prenexStepQuant false)
    (computableInPolyTime_prenexStepQuant true)
  have h2 := hcOr.ite (computableInPolyTime_prenexStepBin .or) h1
  have h3 := hcAnd.ite (computableInPolyTime_prenexStepBin .and) h2
  have h4 := hcRel.ite computableInPolyTime_prenexStepRel h3
  exact polyTime_congr h4 fun p => by
    rcases p with ⟨⟨next, qs, mat, stack⟩, ⟨k, pay, args⟩⟩
    cases k <;> rfl

private theorem elem_enc_le_encList {α : Type} {enc : α ↪ List Bool} {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  have hsum := sum_length_le_length_encList enc l
  have hmem : (enc a).length ∈ l.map fun x => (enc x).length := List.mem_map_of_mem ha
  exact (List.le_sum_of_mem hmem).trans hsum

private theorem length_encList_le_of_forall {α : Type} {enc : α ↪ List Bool} {l : List α} {B : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem length_encNat_le_add_one {n N : ℕ} (h : n ≤ N) :
    (encNat n).length ≤ N + 1 := by
  have hlog := length_encNat_le_log2 h
  have hle : Nat.log2 N ≤ N := Nat.log2_le_self N
  omega

/-- Polynomial-time computability of converting `s : PEFSentence L` to its prenex quantifier-kind
list (`List Bool`, `true = ∃`, `false = ∀`) and quantifier-free matrix token list. -/
theorem computableInPolyTime_prenex :
    ComputableInPolyTime
      (fun s : PEFSentence L => ((prenexKinds s).map qkindToBool, (prenexMatrix s).tokens v))
      (encPEFSentence v) (encPair (encList encBool) (encList encPEFToken)) := by
  have htoks : ComputableInPolyTime (fun s : PEFSentence L => s.formula.tokens v)
      (encPEFSentence v) (encList encPEFToken) := by
    have hid := ComputableInPolyTime.id' (encIn := encList encPEFToken)
    obtain ⟨t, s, htB, hsB, k, St, hfin, tm, htm⟩ := hid
    exact ⟨t, s, htB, hsB, k, St, hfin, tm, fun x => htm (x.formula.tokens v)⟩
  let B : PEFSentence L → ℕ := fun s =>
    let N := (encPEFSentence v s).length
    200 * (N + 1) ^ 3
  have hB : PolyBounded (fun s => (encPEFSentence v s).length) B :=
    ⟨fun n => 200 * (n + 1) ^ 3, by fun_prop, fun _ => le_rfl⟩
  have hfold : ComputableInPolyTime
      (fun s : PEFSentence L => (s.formula.tokens v).foldl prenexStep (0, [], [], [ [] ]))
      (encPEFSentence v) encPrenexState := by
    refine ComputableInPolyTime.foldl' htoks (ComputableInPolyTime.const (0, [], [], [ [] ]))
      computableInPolyTime_prenexStep hB ?_
    intro s i hi
    set ts := s.formula.tokens v
    set N := (encPEFSentence v s).length
    have hts_len : ts.length ≤ N := length_tokens_le_encPEFFormula v s.formula
    have htok_bound : ∀ t ∈ ts, (encNat t.2.1).length ≤ N ∧ t.2.2.length ≤ N ∧
        ∀ a ∈ t.2.2, (encNat a).length ≤ N := by
      intro t ht
      have h1 : (encPEFToken t).length ≤ N := elem_enc_le_encList ht
      rw [length_encPEFToken] at h1
      have hpay : (encNat t.2.1).length ≤ N := by omega
      have hargsL : (encList encNat t.2.2).length ≤ N := by omega
      have hlen : t.2.2.length ≤ N := (length_le_length_encList encNat t.2.2).trans hargsL
      refine ⟨hpay, hlen, fun a ha => (elem_enc_le_encList ha).trans hargsL⟩
    -- Structural invariant on prefix `ts.take j`
    have hinv : ∀ j ≤ ts.length,
        let st := (ts.take j).foldl prenexStep (0, [], [], [ [] ])
        st.1 ≤ j ∧
        st.2.1.length ≤ j ∧
        st.2.2.1.length ≤ j ∧
        (∀ t ∈ st.2.2.1, (encNat t.2.1).length ≤ N ∧ t.2.2.length ≤ N ∧
          ∀ a ∈ t.2.2, (encNat a).length ≤ N + 1) ∧
        st.2.2.2.length ≤ j + 1 ∧
        (∀ env ∈ st.2.2.2, env.length ≤ j ∧
          ∀ p ∈ env, (encNat p.1).length ≤ N ∧ (encNat p.2).length ≤ N + 1) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp
      | succ j ih =>
        intro hj
        have hjlt : j < ts.length := Nat.lt_of_succ_le hj
        rw [List.take_succ_eq_append_getElem hjlt, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hjlt.le
        set st := (ts.take j).foldl prenexStep (0, [], [], [ [] ])
        set t := ts[j]
        obtain ⟨htpay, htlen, htargs⟩ := htok_bound t (List.getElem_mem hjlt)
        have henv_inv : (st.2.2.2.headD []).length ≤ j ∧
            ∀ p ∈ st.2.2.2.headD [], (encNat p.1).length ≤ N ∧ (encNat p.2).length ≤ N + 1 := by
          cases hst : st.2.2.2 with
          | nil => simp
          | cons e es =>
            simpa [hst] using h6 e (by simp [hst])
        have htail_len : st.2.2.2.tail.length ≤ j + 1 := by
          have : st.2.2.2.tail.length ≤ st.2.2.2.length := by simp
          omega
        have htail_inv : ∀ env ∈ st.2.2.2.tail, env.length ≤ j ∧
            ∀ p ∈ env, (encNat p.1).length ≤ N ∧ (encNat p.2).length ≤ N + 1 :=
          fun env henv => h6 env (List.mem_of_mem_tail henv)
        have hlookup : ∀ a ∈ t.2.2,
            (encNat (lookupEnv (st.2.2.2.headD []) a)).length ≤ N + 1 := by
          intro a ha
          unfold lookupEnv
          cases hf : (st.2.2.2.headD []).find? fun p => decide (p.1 = a) with
          | none =>
            simp only [Option.getD_none]
            exact (htargs a ha).trans (Nat.le_succ N)
          | some p =>
            simp only [Option.getD_some]
            exact (henv_inv.2 p (List.mem_of_find?_eq_some hf)).2
        have hst1_len : (encNat st.1).length ≤ N + 1 :=
          length_encNat_le_add_one (by omega)
        unfold prenexStep
        split_ifs <;> dsimp only
        · refine ⟨by omega, by omega, by simp only [List.length_cons]; omega, ?_, by omega, ?_⟩
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ⟨htpay, by simp [htlen], fun a ha => by
                rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha; exact hlookup b hb⟩
            · exact h4 u hu
          · intro env henv
            obtain ⟨hl, hp⟩ := htail_inv env henv
            exact ⟨by omega, hp⟩
        · refine ⟨by omega, by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ⟨by simp [encNat_apply], by simp, fun _ h => by simp at h⟩
            · exact h4 u hu
          · cases hst : st.2.2.2 with
            | nil => simp
            | cons e es => simp only [hst, List.length_cons, List.tail_cons] at h5 ⊢; omega
          · intro env henv
            simp only [List.mem_cons] at henv
            rcases henv with rfl | rfl | henv
            · exact ⟨by omega, henv_inv.2⟩
            · exact ⟨by omega, henv_inv.2⟩
            · obtain ⟨hl, hp⟩ := htail_inv env henv
              exact ⟨by omega, hp⟩
        · refine ⟨by omega, by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ⟨by simp [encNat_apply], by simp, fun _ h => by simp at h⟩
            · exact h4 u hu
          · cases hst : st.2.2.2 with
            | nil => simp
            | cons e es => simp only [hst, List.length_cons, List.tail_cons] at h5 ⊢; omega
          · intro env henv
            simp only [List.mem_cons] at henv
            rcases henv with rfl | rfl | henv
            · exact ⟨by omega, henv_inv.2⟩
            · exact ⟨by omega, henv_inv.2⟩
            · obtain ⟨hl, hp⟩ := htail_inv env henv
              exact ⟨by omega, hp⟩
        · refine ⟨by omega, by simp only [List.length_cons]; omega, by omega, h4, ?_, ?_⟩
          · cases hst : st.2.2.2 with
            | nil => simp
            | cons e es => simp only [hst, List.length_cons, List.tail_cons] at h5 ⊢; omega
          · intro env henv
            simp only [List.mem_cons] at henv
            rcases henv with rfl | henv
            · refine ⟨by simp only [List.length_cons]; omega, fun p hp => ?_⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨htpay, hst1_len⟩
              · exact henv_inv.2 p hp
            · obtain ⟨hl, hp⟩ := htail_inv env henv
              exact ⟨by omega, hp⟩
        · refine ⟨by omega, by simp only [List.length_cons]; omega, by omega, h4, ?_, ?_⟩
          · cases hst : st.2.2.2 with
            | nil => simp
            | cons e es => simp only [hst, List.length_cons, List.tail_cons] at h5 ⊢; omega
          · intro env henv
            simp only [List.mem_cons] at henv
            rcases henv with rfl | henv
            · refine ⟨by simp only [List.length_cons]; omega, fun p hp => ?_⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨htpay, hst1_len⟩
              · exact henv_inv.2 p hp
            · obtain ⟨hl, hp⟩ := htail_inv env henv
              exact ⟨by omega, hp⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv i hi
    set st := (ts.take i).foldl prenexStep (0, [], [], [ [] ])
    have hn_len : (encNat st.1).length ≤ N + 1 := length_encNat_le_add_one (by omega)
    have hqs_len : (encList encBool st.2.1).length ≤ 3 * N := by
      have := length_encList_le_of_forall (enc := encBool) (l := st.2.1) (B := 1)
        (fun _ _ => le_rfl)
      omega
    have hmat_elem : ∀ t ∈ st.2.2.1, (encPEFToken t).length ≤ 10 * (N + 1) ^ 2 := by
      intro t ht
      obtain ⟨hpay, hlen, hargs⟩ := h4 t ht
      have ha : (encList encNat t.2.2).length ≤ N * (2 * (N + 1) + 1) :=
        (length_encList_le_of_forall hargs).trans (Nat.mul_le_mul_right _ hlen)
      rw [length_encPEFToken]
      nlinarith
    have hmat_len : (encList encPEFToken st.2.2.1).length ≤ 22 * (N + 1) ^ 3 := by
      have := length_encList_le_of_forall hmat_elem
      have hle : st.2.2.1.length ≤ N + 1 := by omega
      nlinarith
    have henv_len : ∀ env ∈ st.2.2.2,
        (encList (encPair encNat encNat) env).length ≤ 8 * (N + 1) ^ 2 := by
      intro env henv
      obtain ⟨hl, hp⟩ := h6 env henv
      have hpe : ∀ p ∈ env, (encPair encNat encNat p).length ≤ 3 * (N + 1) + 1 := by
        intro p hpm
        obtain ⟨hp1, hp2⟩ := hp p hpm
        simp only [length_encPair]
        omega
      have := length_encList_le_of_forall hpe
      have hl' : env.length ≤ N + 1 := by omega
      nlinarith
    have hstack_len :
        (encList (encList (encPair encNat encNat)) st.2.2.2).length ≤ 18 * (N + 1) ^ 3 := by
      have := length_encList_le_of_forall henv_len
      have hl' : st.2.2.2.length ≤ N + 1 := by omega
      nlinarith
    have hcube : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide) _
    change (encPrenexState st).length ≤ 200 * (N + 1) ^ 3
    simp only [encPrenexState, length_encPair]
    omega
  have hrevQs : ComputableInPolyTime
      (fun s : PEFSentence L =>
        ((s.formula.tokens v).foldl prenexStep (0, [], [], [ [] ])).2.1.reverse)
      (encPEFSentence v) (encList encBool) :=
    (ComputableInPolyTime.listReverse encBool).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hfold))
  have hrevMat : ComputableInPolyTime
      (fun s : PEFSentence L =>
        ((s.formula.tokens v).foldl prenexStep (0, [], [], [ [] ])).2.2.1.reverse)
      (encPEFSentence v) (encList encPEFToken) :=
    (ComputableInPolyTime.listReverse encPEFToken).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hfold)))
  refine polyTime_congr (hrevQs.prod hrevMat) fun s => ?_
  have h := foldl_prenexStep_tokens v s.formula [] [] 0 [] []
  simp [h, prenexKinds, prenexMatrix]

/-- Polynomial-time computability of reverse-fold quantifier-free evaluation given any
polynomial-time parameterized atom oracle. -/
theorem computableInPolyTime_evalQFTokens {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {toks : γ → List PEFToken}
    {evalAtom : π → ℕ → List ℕ → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (htoks : ComputableInPolyTime toks encIn (encList encPEFToken))
    (hatom : ComputableInPolyTime (fun q : π × ℕ × List ℕ => evalAtom q.1 q.2.1 q.2.2)
      (encPair encP (encPair encNat (encList encNat))) encBool) :
    ComputableInPolyTime (fun x => evalQFTokens (evalAtom (par x)) (toks x)) encIn encBool := by
  have hrev : ComputableInPolyTime (fun x => (toks x).reverse) encIn (encList encPEFToken) :=
    (ComputableInPolyTime.listReverse encPEFToken).comp htoks
  have hstep : ComputableInPolyTime
      (fun q : (π × List Bool) × PEFToken => evalQFStep (evalAtom q.1.1) q.1.2 q.2)
      (encPair (encPair encP (encList encBool)) encPEFToken) (encList encBool) := by
    set encPB := encPair encP (encList encBool)
    set encQ := encPair encPB encPEFToken
    have hP : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.1.1) encQ encP :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hst : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.1.2)
        encQ (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have htok : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.2)
        encQ encPEFToken :=
      ComputableInPolyTime.snd _ _
    have hk : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.2.1)
        encQ encPEFKind :=
      (ComputableInPolyTime.fst _ _).comp htok
    have hpa : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.2.2)
        encQ (encPair encNat (encList encNat)) :=
      (ComputableInPolyTime.snd _ _).comp htok
    have hevA : ComputableInPolyTime
        (fun q : (π × List Bool) × PEFToken => evalAtom q.1.1 q.2.2.1 q.2.2.2) encQ encBool :=
      hatom.comp (hP.prod hpa)
    have hRel := (ComputableInPolyTime.cons encBool).comp (hevA.prod hst)
    have hne1 : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => !q.1.2.isEmpty)
        encQ encBool :=
      ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.listIsEmpty' encBool).comp hst)
    have htail1 : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.1.2.tail)
        encQ (encList encBool) :=
      (ComputableInPolyTime.listTail encBool).comp hst
    have hne2 : ComputableInPolyTime
        (fun q : (π × List Bool) × PEFToken => !q.1.2.tail.isEmpty) encQ encBool :=
      ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.listIsEmpty' encBool).comp htail1)
    have htwo := ComputableInPolyTime.bool_and' hne1 hne2
    have ha : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.1.2.headD false)
        encQ encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) false).comp hst
    have hb : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.1.2.tail.headD false)
        encQ encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) false).comp htail1
    have htail2 : ComputableInPolyTime (fun q : (π × List Bool) × PEFToken => q.1.2.tail.tail)
        encQ (encList encBool) :=
      (ComputableInPolyTime.listTail encBool).comp htail1
    have hAnd := htwo.ite
      ((ComputableInPolyTime.cons encBool).comp
        ((ComputableInPolyTime.bool_and' ha hb).prod htail2))
      hst
    have hOr := htwo.ite
      ((ComputableInPolyTime.cons encBool).comp
        ((ComputableInPolyTime.bool_or' ha hb).prod htail2))
      hst
    have hcRel := ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const PEFKind.rel)
    have hcAnd := ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const PEFKind.and)
    have hcOr := ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const PEFKind.or)
    exact polyTime_congr (hcRel.ite hRel (hcAnd.ite hAnd (hcOr.ite hOr hst))) fun q => by
      rcases q with ⟨⟨p, st⟩, ⟨k, pay, args⟩⟩
      cases k <;> cases st with
      | nil => simp [evalQFStep]
      | cons a st' =>
        cases st' with
        | nil => simp [evalQFStep]
        | cons b rest => simp [evalQFStep]
  obtain ⟨cT, dT, hT⟩ := htoks.polyBounded_length.exists_le
  let B : γ → ℕ := fun x => 3 * (cT * ((encIn x).length + 1) ^ dT)
  have hB : PolyBounded (fun x => (encIn x).length) B :=
    ⟨fun n => 3 * (cT * (n + 1) ^ dT), by fun_prop, fun _ => le_rfl⟩
  have hfold : ComputableInPolyTime
      (fun x => (toks x).reverse.foldl (fun st t => evalQFStep (evalAtom (par x)) st t) [])
      encIn (encList encBool) := by
    refine ComputableInPolyTime.foldlWith (step := fun p st t => evalQFStep (evalAtom p) st t)
      hpar hrev (ComputableInPolyTime.const []) hstep hB ?_
    intro x i hi
    have hlen_step : ∀ (st : List Bool) (t : PEFToken),
        (evalQFStep (evalAtom (par x)) st t).length ≤ st.length + 1 := by
      intro st t
      rcases t with ⟨k, pay, args⟩
      cases k <;> cases st with
      | nil => simp [evalQFStep]
      | cons a st' =>
        cases st' <;> simp [evalQFStep]
    have hlen_fold : ∀ (l : List PEFToken) (st : List Bool),
        (l.foldl (evalQFStep (evalAtom (par x))) st).length ≤ st.length + l.length := by
      intro l
      induction l with
      | nil => intro st; simp
      | cons t l ih =>
        intro st
        have h1 := ih (evalQFStep (evalAtom (par x)) st t)
        have h2 := hlen_step st t
        simp only [List.foldl_cons, List.length_cons]
        omega
    have hl := hlen_fold ((toks x).reverse.take i) []
    have henc := length_encList_le_of_forall (enc := encBool)
      (l := ((toks x).reverse.take i).foldl (evalQFStep (evalAtom (par x))) [])
      (B := 1) (fun _ _ => by rfl)
    have hti : ((toks x).reverse.take i).length ≤ (toks x).length := by
      simp only [List.length_take, List.length_reverse]
      omega
    have htle : (toks x).length ≤ (encList encPEFToken (toks x)).length :=
      length_le_length_encList encPEFToken (toks x)
    have htb := hT x
    dsimp only [B, List.length_nil] at hl henc ⊢
    exact henc.trans (by omega)
  exact (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) false).comp hfold

end PolyTimePrenex

end Papers.arxiv_2408_13840
