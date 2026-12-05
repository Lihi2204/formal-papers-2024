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

public import Papers.arxiv_2408_13840.Duality
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Gadget Translations for Quantified CNF Hardness Reductions

Semantic core of the hardness construction from Section 3 (`lem:marcin-after-bodirsky-et-al`,
`main.tex:225-284`) and the Promise Problems appendix (`lem:marcin-after-bodirsky-et-al-promise`,
`main.tex:860-868`) of `arXiv:2408.13840`.

## Main definitions

* `Papers.arxiv_2408_13840.blockShift`, `Papers.arxiv_2408_13840.shiftPrefix`: disjoint
  variable blocks for encoding quantified Boolean variables.
* `Papers.arxiv_2408_13840.leftBigOr`, `Papers.arxiv_2408_13840.leftBigAnd`: left-associated
  n-ary connectives whose Polish prefix token streams are flat `replicate ++ flatMap`.
* `Papers.arxiv_2408_13840.buildGadgetFormula`: gadget translation of quantified CNFs using
  `∧`-breaking and `∨`-breaking positive equality-free sentences.

## Main results

* `Papers.arxiv_2408_13840.closed_buildGadgetFormula`: translated formulas are closed sentences.
* `Papers.arxiv_2408_13840.buildGadgetFormula_models_of_evalQList`: forward soundness on any
  structure `A` satisfying the active breaking gadgets.
* `Papers.arxiv_2408_13840.not_models_buildGadgetFormula_of_not_evalQList`: backward soundness
  on any structure `B` satisfying the active breaking gadgets.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity

/-! ### Variable bounds, disjoint variable blocks, and left-associated folds -/

/-- Strict upper bound on all variable indices (free or bound) occurring in `φ`. -/
@[expose] def PEFFormula.varBound {L : Language.{0, 0}} : PEFFormula L → ℕ
  | .rel _ args => (Finset.univ.image args).sup (· + 1)
  | .and φ ψ => max φ.varBound ψ.varBound
  | .or φ ψ => max φ.varBound ψ.varBound
  | .all x φ => max (x + 1) φ.varBound
  | .ex x φ => max (x + 1) φ.varBound

theorem PEFFormula.lt_varBound_of_mem_freeVars {L : Language.{0, 0}} :
    ∀ {φ : PEFFormula L} {x : ℕ}, x ∈ φ.freeVars → x < φ.varBound
  | .rel _ args, x, hx =>
    Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hx)
  | .and φ ψ, x, hx => by
    simp only [freeVars, Finset.mem_union] at hx
    rcases hx with h | h
    · exact lt_of_lt_of_le (lt_varBound_of_mem_freeVars h) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_varBound_of_mem_freeVars h) (le_max_right _ _)
  | .or φ ψ, x, hx => by
    simp only [freeVars, Finset.mem_union] at hx
    rcases hx with h | h
    · exact lt_of_lt_of_le (lt_varBound_of_mem_freeVars h) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_varBound_of_mem_freeVars h) (le_max_right _ _)
  | .all _ φ, x, hx => by
    simp only [freeVars, Finset.mem_erase] at hx
    exact lt_of_lt_of_le (lt_varBound_of_mem_freeVars hx.2) (le_max_right _ _)
  | .ex _ φ, x, hx => by
    simp only [freeVars, Finset.mem_erase] at hx
    exact lt_of_lt_of_le (lt_varBound_of_mem_freeVars hx.2) (le_max_right _ _)

/-- Strict upper bound on all variable indices occurring in a quantifier prefix `qs`. -/
@[expose] def prefixVarBound (qs : List (QKind × ℕ)) : ℕ :=
  qs.foldl (fun acc q => max acc (q.2 + 1)) 0

private theorem lt_foldl_max {qs : List (QKind × ℕ)} {acc x : ℕ} :
    (x < acc ∨ ∃ q ∈ qs, x ≤ q.2) → x < qs.foldl (fun a q => max a (q.2 + 1)) acc := by
  induction qs generalizing acc with
  | nil =>
    rintro (h | ⟨_, h, _⟩)
    · exact h
    · simp at h
  | cons q qs ih =>
    intro h
    apply ih
    rcases h with h | ⟨q', hq', hx⟩
    · exact Or.inl (lt_of_lt_of_le h (le_max_left _ _))
    · simp only [List.mem_cons] at hq'
      rcases hq' with rfl | hq'
      · exact Or.inl (lt_of_lt_of_le (Nat.lt_succ_of_le hx) (le_max_right _ _))
      · exact Or.inr ⟨q', hq', hx⟩

theorem lt_prefixVarBound_of_mem {qs : List (QKind × ℕ)} {q : QKind × ℕ} (hq : q ∈ qs) :
    q.2 < prefixVarBound qs :=
  lt_foldl_max (Or.inr ⟨q, hq, le_rfl⟩)

/-- Disjoint variable block map for index `idx` with block width `K`. -/
@[expose] def blockShift (K idx j : ℕ) : ℕ := K * (idx + 1) + j

theorem blockShift_injective (K idx : ℕ) : Function.Injective (blockShift K idx) :=
  fun _ _ h => Nat.add_left_cancel h

theorem blockShift_ne_of_ne {K idx₁ idx₂ j₁ j₂ : ℕ}
    (h₁ : j₁ < K) (h₂ : j₂ < K) (hne : idx₁ ≠ idx₂) :
    blockShift K idx₁ j₁ ≠ blockShift K idx₂ j₂ := by
  unfold blockShift
  intro heq
  have h1 : (K * (idx₁ + 1) + j₁) / K = idx₁ + 1 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h₁, Nat.add_zero]
  have h2 : (K * (idx₂ + 1) + j₂) / K = idx₂ + 1 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h₂, Nat.add_zero]
  rw [heq] at h1
  omega

/-- Shift every variable in a quantifier prefix `qs` into block `idx` of width `K`. -/
@[expose] def shiftPrefix (K idx : ℕ) (qs : List (QKind × ℕ)) : List (QKind × ℕ) :=
  qs.map fun q => (q.1, blockShift K idx q.2)

theorem applyPrefix_rename {L : Language.{0, 0}} (f : ℕ → ℕ) (qs : List (QKind × ℕ))
    (φ : PEFFormula L) :
    (applyPrefix qs φ).rename f =
      applyPrefix (qs.map fun q => (q.1, f q.2)) (φ.rename f) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨_ | _, x⟩ <;> simp [ih]

/-- Left-associated disjunction of a list of formulas, using `fallback` if empty. -/
@[expose] def leftBigOr {L : Language.{0, 0}} (fallback : PEFFormula L) :
    List (PEFFormula L) → PEFFormula L
  | [] => fallback
  | φ :: rest => rest.foldl PEFFormula.or φ

/-- Left-associated conjunction of a list of formulas, using `fallback` if empty. -/
@[expose] def leftBigAnd {L : Language.{0, 0}} (fallback : PEFFormula L) :
    List (PEFFormula L) → PEFFormula L
  | [] => fallback
  | φ :: rest => rest.foldl PEFFormula.and φ

private theorem realize_foldl_or {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (acc : PEFFormula L) (rest : List (PEFFormula L)) (ρ : ℕ → B) :
    (rest.foldl PEFFormula.or acc).Realize B ρ ↔
      acc.Realize B ρ ∨ ∃ ψ ∈ rest, ψ.Realize B ρ := by
  induction rest generalizing acc with
  | nil => simp
  | cons ψ rest ih =>
    simp only [List.foldl_cons, ih, PEFFormula.realize_or, List.mem_cons, exists_eq_or_imp]
    tauto

private theorem realize_foldl_and {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (acc : PEFFormula L) (rest : List (PEFFormula L)) (ρ : ℕ → B) :
    (rest.foldl PEFFormula.and acc).Realize B ρ ↔
      acc.Realize B ρ ∧ ∀ ψ ∈ rest, ψ.Realize B ρ := by
  induction rest generalizing acc with
  | nil => simp
  | cons ψ rest ih =>
    simp only [List.foldl_cons, ih, PEFFormula.realize_and, List.mem_cons, forall_eq_or_imp]
    tauto

theorem realize_leftBigOr {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    {fallback : PEFFormula L} {fs : List (PEFFormula L)} (hne : fs ≠ []) (ρ : ℕ → B) :
    (leftBigOr fallback fs).Realize B ρ ↔ ∃ ψ ∈ fs, ψ.Realize B ρ := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons φ rest =>
    simp only [leftBigOr, realize_foldl_or, List.mem_cons, exists_eq_or_imp]

theorem realize_leftBigAnd {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    {fallback : PEFFormula L} {fs : List (PEFFormula L)} (hne : fs ≠ []) (ρ : ℕ → B) :
    (leftBigAnd fallback fs).Realize B ρ ↔ ∀ ψ ∈ fs, ψ.Realize B ρ := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons φ rest =>
    simp only [leftBigAnd, realize_foldl_and, List.mem_cons, forall_eq_or_imp]

private theorem freeVars_foldl_or {L : Language.{0, 0}}
    (acc : PEFFormula L) (rest : List (PEFFormula L)) :
    ∀ x, x ∈ (rest.foldl PEFFormula.or acc).freeVars ↔
      x ∈ acc.freeVars ∨ ∃ ψ ∈ rest, x ∈ ψ.freeVars := by
  induction rest generalizing acc with
  | nil => intro x; simp
  | cons ψ rest ih =>
    intro x
    simp only [List.foldl_cons, ih, PEFFormula.freeVars_or, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    tauto

private theorem freeVars_foldl_and {L : Language.{0, 0}}
    (acc : PEFFormula L) (rest : List (PEFFormula L)) :
    ∀ x, x ∈ (rest.foldl PEFFormula.and acc).freeVars ↔
      x ∈ acc.freeVars ∨ ∃ ψ ∈ rest, x ∈ ψ.freeVars := by
  induction rest generalizing acc with
  | nil => intro x; simp
  | cons ψ rest ih =>
    intro x
    simp only [List.foldl_cons, ih, PEFFormula.freeVars_and, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    tauto

theorem mem_freeVars_leftBigOr {L : Language.{0, 0}} {fallback : PEFFormula L}
    {fs : List (PEFFormula L)} (hne : fs ≠ []) {x : ℕ} :
    x ∈ (leftBigOr fallback fs).freeVars ↔ ∃ ψ ∈ fs, x ∈ ψ.freeVars := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons φ rest =>
    simp only [leftBigOr, freeVars_foldl_or, List.mem_cons, exists_eq_or_imp]

theorem mem_freeVars_leftBigAnd {L : Language.{0, 0}} {fallback : PEFFormula L}
    {fs : List (PEFFormula L)} (hne : fs ≠ []) {x : ℕ} :
    x ∈ (leftBigAnd fallback fs).freeVars ↔ ∃ ψ ∈ fs, x ∈ ψ.freeVars := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons φ rest =>
    simp only [leftBigAnd, freeVars_foldl_and, List.mem_cons, exists_eq_or_imp]

private theorem tokens_foldl_or {L : Language.{0, 0}} (v : Vocabulary L)
    (acc : PEFFormula L) (rest : List (PEFFormula L)) :
    (rest.foldl PEFFormula.or acc).tokens v =
      List.replicate rest.length (PEFKind.or, 0, []) ++ acc.tokens v ++
        rest.flatMap (·.tokens v) := by
  induction rest generalizing acc with
  | nil => simp
  | cons ψ rest ih =>
    simp only [List.foldl_cons, ih, PEFFormula.tokens_or, List.length_cons, List.flatMap_cons]
    have hrep : List.replicate rest.length (PEFKind.or, 0, []) ++
        ((PEFKind.or, 0, []) :: (acc.tokens v ++ ψ.tokens v)) =
        List.replicate (rest.length + 1) (PEFKind.or, 0, []) ++
          (acc.tokens v ++ ψ.tokens v) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    simp only [List.append_assoc]

private theorem tokens_foldl_and {L : Language.{0, 0}} (v : Vocabulary L)
    (acc : PEFFormula L) (rest : List (PEFFormula L)) :
    (rest.foldl PEFFormula.and acc).tokens v =
      List.replicate rest.length (PEFKind.and, 0, []) ++ acc.tokens v ++
        rest.flatMap (·.tokens v) := by
  induction rest generalizing acc with
  | nil => simp
  | cons ψ rest ih =>
    simp only [List.foldl_cons, ih, PEFFormula.tokens_and, List.length_cons, List.flatMap_cons]
    have hrep : List.replicate rest.length (PEFKind.and, 0, []) ++
        ((PEFKind.and, 0, []) :: (acc.tokens v ++ ψ.tokens v)) =
        List.replicate (rest.length + 1) (PEFKind.and, 0, []) ++
          (acc.tokens v ++ ψ.tokens v) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    simp only [List.append_assoc]

theorem tokens_leftBigOr {L : Language.{0, 0}} (v : Vocabulary L) {fallback : PEFFormula L}
    {fs : List (PEFFormula L)} (hne : fs ≠ []) :
    (leftBigOr fallback fs).tokens v =
      List.replicate (fs.length - 1) (PEFKind.or, 0, []) ++ fs.flatMap (·.tokens v) := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons φ rest =>
    simp only [leftBigOr, tokens_foldl_or, List.length_cons, Nat.add_sub_cancel,
      List.flatMap_cons, List.append_assoc]

theorem tokens_leftBigAnd {L : Language.{0, 0}} (v : Vocabulary L) {fallback : PEFFormula L}
    {fs : List (PEFFormula L)} (hne : fs ≠ []) :
    (leftBigAnd fallback fs).tokens v =
      List.replicate (fs.length - 1) (PEFKind.and, 0, []) ++ fs.flatMap (·.tokens v) := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons φ rest =>
    simp only [leftBigAnd, tokens_foldl_and, List.length_cons, Nat.add_sub_cancel,
      List.flatMap_cons, List.append_assoc]

theorem tokens_applyPrefix {L : Language.{0, 0}} (v : Vocabulary L)
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    (applyPrefix qs φ).tokens v =
      qs.map (fun q => (match q.1 with | .all => PEFKind.all | .ex => PEFKind.ex, q.2, [])) ++
        φ.tokens v := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨_ | _, x⟩ <;> simp [ih]

/-- Rename variables inside a single `PEFToken`. -/
@[expose] def renameToken (f : ℕ → ℕ) : PEFToken → PEFToken
  | (.rel, idx, args) => (.rel, idx, args.map f)
  | (.and, _, _) => (.and, 0, [])
  | (.or, _, _) => (.or, 0, [])
  | (.all, x, _) => (.all, f x, [])
  | (.ex, x, _) => (.ex, f x, [])

theorem PEFFormula.tokens_rename {L : Language.{0, 0}} (v : Vocabulary L) (f : ℕ → ℕ) :
    ∀ φ : PEFFormula L, (φ.rename f).tokens v = (φ.tokens v).map (renameToken f)
  | .rel r args => by
    simp [renameToken, List.map_ofFn]
  | .and φ ψ => by
    simp [renameToken, tokens_rename v f φ,
      tokens_rename v f ψ]
  | .or φ ψ => by
    simp [renameToken, tokens_rename v f φ,
      tokens_rename v f ψ]
  | .all x φ => by
    simp [renameToken, tokens_rename v f φ]
  | .ex x φ => by
    simp [renameToken, tokens_rename v f φ]

/-! ### Core quantified-CNF gadget translation and monotonicity correctness -/

section GadgetTranslation

variable {L : Language.{0, 0}}

/-- Quantifier list semantics over a CNF formula: `(true, x)` binds `∃ x` and `(false, x)` binds
`∀ x`. -/
@[expose] def evalQList : List (Bool × ℕ) → (ℕ → Bool) → CNF ℕ → Prop
  | [], σ, M => M.eval σ = true
  | (true, x) :: rest, σ, M => ∃ b : Bool, evalQList rest (Function.update σ x b) M
  | (false, x) :: rest, σ, M => ∀ b : Bool, evalQList rest (Function.update σ x b) M

@[simp] theorem evalQList_nil (σ : ℕ → Bool) (M : CNF ℕ) :
    evalQList [] σ M ↔ M.eval σ = true := Iff.rfl
@[simp] theorem evalQList_cons_true (x : ℕ) (rest : List (Bool × ℕ)) (σ : ℕ → Bool) (M : CNF ℕ) :
    evalQList ((true, x) :: rest) σ M ↔ ∃ b : Bool, evalQList rest (Function.update σ x b) M :=
  Iff.rfl
@[simp] theorem evalQList_cons_false (x : ℕ) (rest : List (Bool × ℕ)) (σ : ℕ → Bool) (M : CNF ℕ) :
    evalQList ((false, x) :: rest) σ M ↔ ∀ b : Bool, evalQList rest (Function.update σ x b) M :=
  Iff.rfl

/-- Flatten alternating `(∃ x, ∀ y)` rounds into a `List (Bool × ℕ)`. -/
@[expose] def roundsToQList (rs : List (ℕ × ℕ)) : List (Bool × ℕ) :=
  rs.flatMap fun p => [(true, p.1), (false, p.2)]

theorem map_snd_roundsToQList (rs : List (ℕ × ℕ)) :
    (roundsToQList rs).map Prod.snd = QBF.roundVars rs := by
  simp [roundsToQList, QBF.roundVars, List.map_flatMap]

theorem evalQList_roundsToQList (rs : List (ℕ × ℕ)) (σ : ℕ → Bool) (M : CNF ℕ) :
    evalQList (roundsToQList rs) σ M ↔ (QBF.rounds rs (QBF.ofCNF M)).eval σ = true := by
  induction rs generalizing σ with
  | nil =>
    simp [roundsToQList, QBF.rounds, QBF.eval_ofCNF]
  | cons p rs ih =>
    simp only [roundsToQList, List.flatMap_cons, List.cons_append, List.nil_append, evalQList,
      QBF.rounds, List.foldr_cons, QBF.eval_ex_eq_true_iff, QBF.eval_all_eq_true_iff]
    exact exists_congr fun b => forall_congr' fun c => ih _

/-- Find the innermost (last) binder entry `((isEx, v), idx)` for variable `v` in `qlist`. -/
@[expose] def findLastBinder (qlist : List (Bool × ℕ)) (v : ℕ) : Option ((Bool × ℕ) × ℕ) :=
  qlist.zipIdx.reverse.find? fun e => e.1.2 == v

/-- Map a literal `(v, b)` to its gadget formula using its innermost binder in `qlist`. -/
@[expose] def litToGadget (K : ℕ) (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L)
    (qlist : List (Bool × ℕ)) (l : ℕ × Bool) : PEFFormula L :=
  match findLastBinder qlist l.1 with
  | some ((true, _), idx) => (if l.2 then φ₁ else φ₂).rename (blockShift K idx)
  | some ((false, _), idx) => (if l.2 then ψ₁ else ψ₂).rename (blockShift K idx)
  | none => φ₁

/-- Quantifier prefix assembled from `qlist` using `qsE` for `∃` and `qsU` for `∀`. -/
@[expose] def buildGadgetPrefix (K : ℕ) (qsE qsU : List (QKind × ℕ))
    (qlist : List (Bool × ℕ)) : List (QKind × ℕ) :=
  qlist.zipIdx.flatMap fun e => shiftPrefix K e.2 (if e.1.1 then qsE else qsU)

/-- Matrix formula obtained from a nonempty CNF of nonempty clauses. -/
@[expose] def buildGadgetMatrix (K : ℕ) (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L)
    (qlist : List (Bool × ℕ)) (M : CNF ℕ) : PEFFormula L :=
  leftBigAnd φ₁ (M.map fun c => leftBigOr φ₁ (c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist)))

/-- Full translated formula for a nonempty closed CNF `M` under quantifier list `qlist`. -/
@[expose] def buildGadgetFormula (K : ℕ) (qsE qsU : List (QKind × ℕ))
    (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L) (qlist : List (Bool × ℕ)) (M : CNF ℕ) : PEFFormula L :=
  applyPrefix (buildGadgetPrefix K qsE qsU qlist) (buildGadgetMatrix K φ₁ φ₂ ψ₁ ψ₂ qlist M)

private theorem findLastBinder_some_spec {qlist : List (Bool × ℕ)} {v : ℕ}
    {isEx : Bool} {v' idx : ℕ}
    (h : findLastBinder qlist v = some ((isEx, v'), idx)) :
    ∃ hlt : idx < qlist.length, qlist[idx]'hlt = (isEx, v) ∧
      ∀ j (hj : j < qlist.length), idx < j → (qlist[j]'hj).2 ≠ v := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  have hv : v' = v := by simpa using hp
  subst hv
  rw [List.mem_reverse] at hm
  have hzm := List.mem_zipIdx hm
  have hlt : idx < qlist.length := by omega
  have hget : qlist[idx]'hlt = (isEx, v') := by
    have := hzm.2.2
    simpa [Nat.sub_zero] using this.symm
  refine ⟨hlt, hget, ?_⟩
  intro j hj hgt heq
  obtain ⟨_, pre, post, hrev, hpre⟩ := List.find?_eq_some_iff_append.mp h
  have hnodup : qlist.zipIdx.reverse.Nodup := by
    rw [List.nodup_reverse, List.nodup_iff_injective_getElem]
    intro a b hab
    exact Fin.ext (by simpa using congrArg Prod.snd hab)
  have hidx_pos : qlist.length - 1 - idx < qlist.zipIdx.reverse.length := by simp; omega
  have h1 : qlist.zipIdx.reverse[pre.length]'(by rw [hrev]; simp) = ((isEx, v'), idx) := by
    simp [hrev]
  have h2 : qlist.zipIdx.reverse[qlist.length - 1 - idx]'hidx_pos = ((isEx, v'), idx) := by
    rw [List.getElem_reverse]
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add]
    have hsub : qlist.length - 1 - (qlist.length - 1 - idx) = idx := by omega
    simp [hsub, hget]
  have hpre_len : pre.length = qlist.length - 1 - idx :=
    (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans h2.symm)
  have hj_lt_pre : qlist.length - 1 - j < pre.length := by omega
  have hj_lt_rev : qlist.length - 1 - j < qlist.zipIdx.reverse.length := by simp; omega
  have hmem_pre : qlist.zipIdx.reverse[qlist.length - 1 - j]'hj_lt_rev ∈ pre := by
    have hget_app : (pre ++ ((isEx, v'), idx) :: post)[qlist.length - 1 - j]'(by
      rw [← hrev]; exact hj_lt_rev) = pre[qlist.length - 1 - j]'hj_lt_pre :=
      List.getElem_append_left hj_lt_pre
    have hget_rev : qlist.zipIdx.reverse[qlist.length - 1 - j]'hj_lt_rev =
        pre[qlist.length - 1 - j]'hj_lt_pre := by
      simpa [hrev] using hget_app
    rw [hget_rev]
    exact List.getElem_mem hj_lt_pre
  have hval_j : qlist.zipIdx.reverse[qlist.length - 1 - j]'hj_lt_rev = (qlist[j]'hj, j) := by
    rw [List.getElem_reverse]
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add]
    have hsub : qlist.length - 1 - (qlist.length - 1 - j) = j := by omega
    simp [hsub]
  rw [hval_j] at hmem_pre
  have hbad := hpre _ hmem_pre
  simp [heq] at hbad

private theorem findLastBinder_isSome_of_mem {qlist : List (Bool × ℕ)} {v : ℕ}
    (hv : v ∈ qlist.map Prod.snd) : (findLastBinder qlist v).isSome = true := by
  rw [List.mem_map] at hv
  obtain ⟨⟨b, v'⟩, hmem, rfl⟩ := hv
  rw [findLastBinder, List.find?_isSome]
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  refine ⟨((b, v'), idx), ?_, by simp⟩
  rw [List.mem_reverse]
  have hzi : (qlist.zipIdx)[idx]'(by simp [hidx]) = ((b, v'), idx) := by
    simp [List.getElem_zipIdx, hget]
  rw [← hzi]
  exact List.getElem_mem _

theorem closed_buildGadgetFormula {K : ℕ} {qsE qsU : List (QKind × ℕ)}
    {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L} {qlist : List (Bool × ℕ)} {M : CNF ℕ}
    (hclE : (applyPrefix qsE (φ₁.and φ₂)).Closed)
    (hclU : (applyPrefix qsU (ψ₁.or ψ₂)).Closed)
    (hMne : M ≠ []) (hCne : ∀ c ∈ M, c ≠ [])
    (hclosed : ∀ c ∈ M, ∀ l ∈ c, l.1 ∈ qlist.map Prod.snd) :
    (buildGadgetFormula K qsE qsU φ₁ φ₂ ψ₁ ψ₂ qlist M).Closed := by
  rw [buildGadgetFormula, closed_applyPrefix_iff]
  intro y hy
  have hMmap : M.map (fun c => leftBigOr φ₁ (c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist))) ≠ [] := by
    simpa using hMne
  rw [buildGadgetMatrix, mem_freeVars_leftBigAnd hMmap] at hy
  obtain ⟨fc, hfc, hy⟩ := hy
  rw [List.mem_map] at hfc
  obtain ⟨c, hc, rfl⟩ := hfc
  have hcMap : c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist) ≠ [] := by
    simpa using hCne c hc
  rw [mem_freeVars_leftBigOr hcMap] at hy
  obtain ⟨fl, hfl, hy⟩ := hy
  rw [List.mem_map] at hfl
  obtain ⟨l, hl, rfl⟩ := hfl
  have hsome := findLastBinder_isSome_of_mem (hclosed c hc l hl)
  cases hfind : findLastBinder qlist l.1 with
  | none => simp [hfind] at hsome
  | some e =>
    rcases e with ⟨⟨isEx, v'⟩, idx⟩
    obtain ⟨hlt, hget, _⟩ := findLastBinder_some_spec hfind
    have hmem_zip : ((isEx, l.1), idx) ∈ qlist.zipIdx := by
      have hzi : (qlist.zipIdx)[idx]'(by simp [hlt]) = ((isEx, l.1), idx) := by
        simp [List.getElem_zipIdx, hget]
      rw [← hzi]
      exact List.getElem_mem _
    simp only [litToGadget, hfind] at hy
    rw [buildGadgetPrefix, List.mem_map]
    cases isEx with
    | true =>
      rw [PEFFormula.freeVars_rename_of_inj (blockShift_injective K idx), Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hzE : z ∈ qsE.map Prod.snd := by
        rw [closed_applyPrefix_iff] at hclE
        apply hclE
        cases hl2 : l.2 <;>
          simp only [hl2, Bool.false_eq_true, ↓reduceIte, PEFFormula.freeVars_and,
            Finset.mem_union] at hz ⊢
        · exact Or.inr hz
        · exact Or.inl hz
      rw [List.mem_map] at hzE
      obtain ⟨q, hq, rfl⟩ := hzE
      refine ⟨(q.1, blockShift K idx q.2), ?_, rfl⟩
      rw [List.mem_flatMap]
      refine ⟨((true, l.1), idx), hmem_zip, ?_⟩
      simpa [shiftPrefix] using List.mem_map_of_mem (f := fun q => (q.1, blockShift K idx q.2)) hq
    | false =>
      rw [PEFFormula.freeVars_rename_of_inj (blockShift_injective K idx), Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hzU : z ∈ qsU.map Prod.snd := by
        rw [closed_applyPrefix_iff] at hclU
        apply hclU
        cases hl2 : l.2 <;>
          simp only [hl2, Bool.false_eq_true, ↓reduceIte, PEFFormula.freeVars_or,
            Finset.mem_union] at hz ⊢
        · exact Or.inr hz
        · exact Or.inl hz
      rw [List.mem_map] at hzU
      obtain ⟨q, hq, rfl⟩ := hzU
      refine ⟨(q.1, blockShift K idx q.2), ?_, rfl⟩
      rw [List.mem_flatMap]
      refine ⟨((false, l.1), idx), hmem_zip, ?_⟩
      simpa [shiftPrefix] using List.mem_map_of_mem (f := fun q => (q.1, blockShift K idx q.2)) hq

private theorem realize_rename_block_unchanged {B : Type*} [L.Structure B]
    {φ : PEFFormula L} {K idx₁ idx₂ : ℕ} (hK : ∀ z ∈ φ.freeVars, z < K) (hne : idx₁ ≠ idx₂)
    {qs : List (QKind × ℕ)} (hqs : ∀ q ∈ qs, q.2 < K)
    {ρ₁ ρ₂ : ℕ → B} (hagree : ∀ v, v ∉ (shiftPrefix K idx₂ qs).map Prod.snd → ρ₁ v = ρ₂ v) :
    (φ.rename (blockShift K idx₁)).Realize B ρ₁ ↔ (φ.rename (blockShift K idx₁)).Realize B ρ₂ := by
  apply PEFFormula.realize_congr
  intro y hy
  rw [PEFFormula.freeVars_rename_of_inj (blockShift_injective K idx₁), Finset.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  apply hagree
  intro hmem
  rw [shiftPrefix, List.mem_map] at hmem
  obtain ⟨_, hq', heq⟩ := hmem
  rw [List.mem_map] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  exact blockShift_ne_of_ne (hK z hz) (hqs q hq) hne heq.symm

private theorem realize_applyPrefix_shift_of_models {B : Type*} [L.Structure B]
    {K idx : ℕ} {qs : List (QKind × ℕ)} {G R : PEFFormula L} {ρ : ℕ → B}
    (hG : (applyPrefix qs G).Models B)
    (hstep : ∀ ρ' : ℕ → B,
      (∀ v, v ∉ (shiftPrefix K idx qs).map Prod.snd → ρ' v = ρ v) →
      (G.rename (blockShift K idx)).Realize B ρ' → R.Realize B ρ') :
    (applyPrefix (shiftPrefix K idx qs) R).Realize B ρ := by
  have hG' : (applyPrefix (shiftPrefix K idx qs) (G.rename (blockShift K idx))).Realize B ρ := by
    rw [shiftPrefix, ← applyPrefix_rename,
      PEFFormula.realize_rename_of_inj (blockShift_injective K idx)]
    exact hG (ρ ∘ blockShift K idx)
  have hgen : ∀ (qs' : List (QKind × ℕ)) (F₁ F₂ : PEFFormula L) (ρ₀ : ℕ → B),
      (applyPrefix qs' F₁).Realize B ρ₀ →
      (∀ ρ', (∀ v, v ∉ qs'.map Prod.snd → ρ' v = ρ₀ v) → F₁.Realize B ρ' → F₂.Realize B ρ') →
      (applyPrefix qs' F₂).Realize B ρ₀ := by
    intro qs' F₁ F₂
    induction qs' with
    | nil =>
      intro ρ₀ h₁ himp
      exact himp ρ₀ (fun _ _ => rfl) h₁
    | cons q qs' ih =>
      intro ρ₀ h₁ himp
      rcases q with ⟨_ | _, x⟩
      · intro a
        exact ih (Function.update ρ₀ x a) (h₁ a) fun ρ' hagree hF₁ =>
          himp ρ' (fun v hv => by
            have hvx : v ≠ x := fun h => hv (by simp [h])
            have hv' : v ∉ qs'.map Prod.snd := fun h => hv (by simp [h])
            rw [hagree v hv', Function.update_of_ne hvx]) hF₁
      · obtain ⟨a, ha⟩ := h₁
        exact ⟨a, ih (Function.update ρ₀ x a) ha fun ρ' hagree hF₁ =>
          himp ρ' (fun v hv => by
            have hvx : v ≠ x := fun h => hv (by simp [h])
            have hv' : v ∉ qs'.map Prod.snd := fun h => hv (by simp [h])
            rw [hagree v hv', Function.update_of_ne hvx]) hF₁⟩
  exact hgen (shiftPrefix K idx qs) (G.rename (blockShift K idx)) R ρ hG' hstep

private theorem not_realize_applyPrefix_shift_of_not_models {B : Type*} [L.Structure B]
    {K idx : ℕ} {qs : List (QKind × ℕ)} {G R : PEFFormula L} {ρ : ℕ → B}
    (hcl : (applyPrefix qs G).Closed)
    (hnotG : ¬ (applyPrefix qs G).Models B)
    (hstep : ∀ ρ' : ℕ → B,
      (∀ v, v ∉ (shiftPrefix K idx qs).map Prod.snd → ρ' v = ρ v) →
      R.Realize B ρ' → (G.rename (blockShift K idx)).Realize B ρ') :
    ¬ (applyPrefix (shiftPrefix K idx qs) R).Realize B ρ := by
  intro hR
  have hgen : ∀ (qs' : List (QKind × ℕ)) (F₁ F₂ : PEFFormula L) (ρ₀ : ℕ → B),
      (applyPrefix qs' F₁).Realize B ρ₀ →
      (∀ ρ', (∀ v, v ∉ qs'.map Prod.snd → ρ' v = ρ₀ v) → F₁.Realize B ρ' → F₂.Realize B ρ') →
      (applyPrefix qs' F₂).Realize B ρ₀ := by
    intro qs' F₁ F₂
    induction qs' with
    | nil =>
      intro ρ₀ h₁ himp
      exact himp ρ₀ (fun _ _ => rfl) h₁
    | cons q qs' ih =>
      intro ρ₀ h₁ himp
      rcases q with ⟨_ | _, x⟩
      · intro a
        exact ih (Function.update ρ₀ x a) (h₁ a) fun ρ' hagree hF₁ =>
          himp ρ' (fun v hv => by
            have hvx : v ≠ x := fun h => hv (by simp [h])
            have hv' : v ∉ qs'.map Prod.snd := fun h => hv (by simp [h])
            rw [hagree v hv', Function.update_of_ne hvx]) hF₁
      · obtain ⟨a, ha⟩ := h₁
        exact ⟨a, ih (Function.update ρ₀ x a) ha fun ρ' hagree hF₁ =>
          himp ρ' (fun v hv => by
            have hvx : v ≠ x := fun h => hv (by simp [h])
            have hv' : v ∉ qs'.map Prod.snd := fun h => hv (by simp [h])
            rw [hagree v hv', Function.update_of_ne hvx]) hF₁⟩
  have hG' : (applyPrefix (shiftPrefix K idx qs) (G.rename (blockShift K idx))).Realize B ρ :=
    hgen _ _ _ ρ hR hstep
  rw [shiftPrefix, ← applyPrefix_rename,
    PEFFormula.realize_rename_of_inj (blockShift_injective K idx)] at hG'
  exact hnotG ((PEFFormula.models_iff_realize_of_closed hcl (ρ ∘ blockShift K idx)).mpr hG')

/-- Block width strictly exceeding every variable index in the `∧`- and `∨`-breaking gadgets. -/
@[expose] def gadgetWidth (qsE qsU : List (QKind × ℕ))
    (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L) : ℕ :=
  max (max (prefixVarBound qsE) (prefixVarBound qsU))
    (max (max φ₁.varBound φ₂.varBound) (max ψ₁.varBound ψ₂.varBound)) + 1

private theorem realize_lit_of_inv_pos {A : Type*} [L.Structure A]
    {qsE qsU : List (QKind × ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L}
    {qlist : List (Bool × ℕ)} {σ : ℕ → Bool} {ρ : ℕ → A}
    (hinv : ∀ j (hj : j < qlist.length),
      let isEx := (qlist[j]'hj).1
      let v := (qlist[j]'hj).2
      (∀ j' (hj' : j' < qlist.length), j < j' → (qlist[j']'hj').2 ≠ v) →
      if isEx then
        ((if σ v then φ₁ else φ₂).rename (blockShift (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) j)).Realize
          A ρ
      else
        ((if σ v then ψ₁ else ψ₂).rename (blockShift (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) j)).Realize
          A ρ)
    {l : ℕ × Bool} (hmem : l.1 ∈ qlist.map Prod.snd) (hl : Literal.eval σ l = true) :
    (litToGadget (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) φ₁ φ₂ ψ₁ ψ₂ qlist l).Realize A ρ := by
  have hsome := findLastBinder_isSome_of_mem hmem
  cases hfind : findLastBinder qlist l.1 with
  | none => simp [hfind] at hsome
  | some e =>
    rcases e with ⟨⟨isEx, v'⟩, idx⟩
    obtain ⟨hlt, hget, hlast⟩ := findLastBinder_some_spec hfind
    have hσ : σ l.1 = l.2 := by
      simpa [Literal.eval_eq_true_iff] using hl
    have hi := hinv idx hlt
    simp only [hget] at hi
    have hi' := hi hlast
    rw [hσ] at hi'
    simp only [litToGadget, hfind] at hi' ⊢
    cases isEx <;> simpa using hi'

private theorem not_realize_lit_of_inv_neg {B : Type*} [L.Structure B]
    {qsE qsU : List (QKind × ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L}
    {qlist : List (Bool × ℕ)} {σ : ℕ → Bool} {ρ : ℕ → B}
    (hinv : ∀ j (hj : j < qlist.length),
      let isEx := (qlist[j]'hj).1
      let v := (qlist[j]'hj).2
      (∀ j' (hj' : j' < qlist.length), j < j' → (qlist[j']'hj').2 ≠ v) →
      if isEx then
        ¬ ((if !σ v then φ₁ else φ₂).rename
          (blockShift (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) j)).Realize B ρ
      else
        ¬ ((if !σ v then ψ₁ else ψ₂).rename
          (blockShift (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) j)).Realize B ρ)
    {l : ℕ × Bool} (hmem : l.1 ∈ qlist.map Prod.snd) (hl : Literal.eval σ l = false) :
    ¬ (litToGadget (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) φ₁ φ₂ ψ₁ ψ₂ qlist l).Realize B ρ := by
  have hsome := findLastBinder_isSome_of_mem hmem
  cases hfind : findLastBinder qlist l.1 with
  | none => simp [hfind] at hsome
  | some e =>
    rcases e with ⟨⟨isEx, v'⟩, idx⟩
    obtain ⟨hlt, hget, hlast⟩ := findLastBinder_some_spec hfind
    have hσ : (!σ l.1) = l.2 := by
      cases hl2 : l.2 <;> cases hsv : σ l.1 <;> simp [Literal.eval, hl2, hsv] at hl ⊢
    have hi := hinv idx hlt
    simp only [hget] at hi
    have hi' := hi hlast
    rw [hσ] at hi'
    simp only [litToGadget, hfind] at hi' ⊢
    cases isEx <;> simpa using hi'

/-- Forward soundness of the gadget translation on any structure `A` satisfying the active
breaking gadgets (`FormulaBreaksAnd` for existential quantifiers and `FormulaBreaksOr` for
universal quantifiers). -/
theorem buildGadgetFormula_models_of_evalQList {A : Type*} [L.Structure A]
    {qsE qsU : List (QKind × ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L}
    {qlist : List (Bool × ℕ)} {M : CNF ℕ}
    (hE : (∃ x, (true, x) ∈ qlist) → FormulaBreaksAnd L A qsE φ₁ φ₂)
    (hU : (∃ x, (false, x) ∈ qlist) → FormulaBreaksOr L A qsU ψ₁ ψ₂)
    (hMne : M ≠ []) (hCne : ∀ c ∈ M, c ≠ [])
    (hclosed : ∀ c ∈ M, ∀ l ∈ c, l.1 ∈ qlist.map Prod.snd)
    (heval : evalQList qlist (fun _ => false) M) :
    (buildGadgetFormula (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) qsE qsU φ₁ φ₂ ψ₁ ψ₂ qlist M).Models
      A := by
  set K := gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂
  have hltφ₁ : ∀ z ∈ φ₁.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltφ₂ : ∀ z ∈ φ₂.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltψ₁ : ∀ z ∈ ψ₁.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltψ₂ : ∀ z ∈ ψ₂.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltqsE : ∀ q ∈ qsE, q.2 < K := fun q hq => by
    have := lt_prefixVarBound_of_mem hq; dsimp only [K, gadgetWidth]; omega
  have hltqsU : ∀ q ∈ qsU, q.2 < K := fun q hq => by
    have := lt_prefixVarBound_of_mem hq; dsimp only [K, gadgetWidth]; omega
  have haux : ∀ (rem : ℕ) (k : ℕ) (hk : k + rem = qlist.length)
      (σ : ℕ → Bool) (ρ : ℕ → A),
        (∀ j (hj : j < k),
          let isEx := (qlist[j]'(by omega)).1
          let v := (qlist[j]'(by omega)).2
          (∀ j' (hj' : j' < k), j < j' → (qlist[j']'(by omega)).2 ≠ v) →
          if isEx then
            ((if σ v then φ₁ else φ₂).rename (blockShift K j)).Realize A ρ
          else
            ((if σ v then ψ₁ else ψ₂).rename (blockShift K j)).Realize A ρ) →
        evalQList (qlist.drop k) σ M →
        (applyPrefix
          ((qlist.zipIdx.drop k).flatMap fun e => shiftPrefix K e.2 (if e.1.1 then qsE else qsU))
          (buildGadgetMatrix K φ₁ φ₂ ψ₁ ψ₂ qlist M)).Realize A ρ := by
    intro rem
    induction rem with
    | zero =>
      intro k hk σ ρ hinv hev
      have hk' : k = qlist.length := by omega
      subst hk'
      simp only [List.drop_length, evalQList] at hev
      have hdrop : qlist.zipIdx.drop qlist.length = [] := by simp
      simp only [hdrop, List.flatMap_nil, applyPrefix_nil]
      have hMmap : M.map (fun c => leftBigOr φ₁ (c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist))) ≠ [] :=
        by simpa using hMne
      rw [buildGadgetMatrix, realize_leftBigAnd hMmap]
      intro fc hfc
      rw [List.mem_map] at hfc
      obtain ⟨c, hc, rfl⟩ := hfc
      have hcMap : c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist) ≠ [] := by simpa using hCne c hc
      rw [realize_leftBigOr hcMap]
      have hceval : c.eval σ = true := by
        simp only [CNF.eval, List.all_eq_true] at hev
        exact hev c hc
      simp only [Clause.eval, List.any_eq_true] at hceval
      obtain ⟨l, hl, hle⟩ := hceval
      refine ⟨litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist l, List.mem_map_of_mem hl, ?_⟩
      exact realize_lit_of_inv_pos hinv (hclosed c hc l hl) hle
    | succ rem ih =>
      intro k hk σ ρ hinv hev
      have hkl : k < qlist.length := by omega
      have hdrop_q : qlist.drop k = qlist[k] :: qlist.drop (k + 1) := List.drop_eq_getElem_cons hkl
      have hdrop_z : qlist.zipIdx.drop k = (qlist[k], k) :: qlist.zipIdx.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkl])]
        simp
      rw [hdrop_z, List.flatMap_cons, applyPrefix_append]
      rw [hdrop_q] at hev
      cases hqk : qlist[k] with
      | mk isEx x =>
        rw [hqk] at hev
        have hmem_k : (isEx, x) ∈ qlist := hqk ▸ List.getElem_mem hkl
        have hkeep : ∀ (qs : List (QKind × ℕ)) (hqs : ∀ q ∈ qs, q.2 < K) (b : Bool)
            (ρ' : ℕ → A)
            (hagree : ∀ v, v ∉ (shiftPrefix K k qs).map Prod.snd → ρ' v = ρ v)
            (hnew : if isEx then ((if b then φ₁ else φ₂).rename (blockShift K k)).Realize A ρ'
              else ((if b then ψ₁ else ψ₂).rename (blockShift K k)).Realize A ρ'),
            ∀ j (hj : j < k + 1),
              let isExj := (qlist[j]'(by omega)).1
              let vj := (qlist[j]'(by omega)).2
              (∀ j' (hj' : j' < k + 1), j < j' → (qlist[j']'(by omega)).2 ≠ vj) →
              if isExj then
                ((if Function.update σ x b vj then φ₁ else φ₂).rename (blockShift K j)).Realize
                  A ρ'
              else
                ((if Function.update σ x b vj then ψ₁ else ψ₂).rename (blockShift K j)).Realize
                  A ρ' := by
          intro qs hqs b ρ' hagree hnew j hj
          dsimp only
          intro hlast
          by_cases hjk : j = k
          · subst hjk
            simp only [hqk, Function.update_self]
            exact hnew
          · have hlt : j < k := by omega
            have hvne : (qlist[j]'(by omega)).2 ≠ x := by
              have := hlast k (Nat.lt_succ_self k) hlt
              exact Ne.symm (by simpa [hqk] using this)
            have hlast' : ∀ j' (hj' : j' < k), j < j' →
                (qlist[j']'(by omega)).2 ≠ (qlist[j]'(by omega)).2 :=
              fun j' hj' hlt' => hlast j' (Nat.lt_succ_of_lt hj') hlt'
            have hold := hinv j hlt hlast'
            simp only [Function.update_of_ne hvne]
            cases hje : (qlist[j]'(by omega)).1
            · simp only [hje, Bool.false_eq_true, ↓reduceIte] at hold ⊢
              have hltf : ∀ z ∈ (if σ (qlist[j]'(by omega)).2 then ψ₁ else ψ₂).freeVars, z < K :=
                by split <;> assumption
              exact (realize_rename_block_unchanged hltf hjk hqs hagree).mpr hold
            · simp only [hje, ↓reduceIte] at hold ⊢
              have hltf : ∀ z ∈ (if σ (qlist[j]'(by omega)).2 then φ₁ else φ₂).freeVars, z < K :=
                by split <;> assumption
              exact (realize_rename_block_unchanged hltf hjk hqs hagree).mpr hold
        cases isEx with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨_, _, hφ₁, hφ₂⟩ := hE ⟨x, hmem_k⟩
          obtain ⟨b, hb⟩ := hev
          refine realize_applyPrefix_shift_of_models (G := if b then φ₁ else φ₂)
            (by cases b <;> assumption) fun ρ' hagree hG => ?_
          exact ih (k + 1) (by omega) (Function.update σ x b) ρ'
            (hkeep qsE hltqsE b ρ' hagree hG) hb
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, hψ, _, _⟩ := hU ⟨x, hmem_k⟩
          refine realize_applyPrefix_shift_of_models (G := ψ₁.or ψ₂) hψ fun ρ' hagree hG => ?_
          simp only [PEFFormula.rename_or, PEFFormula.realize_or] at hG
          rcases hG with h1 | h2
          · exact ih (k + 1) (by omega) (Function.update σ x true) ρ'
              (hkeep qsU hltqsU true ρ' hagree h1) (hev true)
          · exact ih (k + 1) (by omega) (Function.update σ x false) ρ'
              (hkeep qsU hltqsU false ρ' hagree h2) (hev false)
  intro ρ
  simpa [buildGadgetFormula, buildGadgetPrefix] using
    haux qlist.length 0 (Nat.zero_add _) (fun _ => false) ρ
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) heval

/-- Backward soundness (completeness of the reduction) on any structure `B` satisfying the active
breaking gadgets. -/
theorem not_models_buildGadgetFormula_of_not_evalQList {B : Type*} [Nonempty B] [L.Structure B]
    {qsE qsU : List (QKind × ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L}
    {qlist : List (Bool × ℕ)} {M : CNF ℕ}
    (hE : (∃ x, (true, x) ∈ qlist) → FormulaBreaksAnd L B qsE φ₁ φ₂)
    (hU : (∃ x, (false, x) ∈ qlist) → FormulaBreaksOr L B qsU ψ₁ ψ₂)
    (hMne : M ≠ []) (hCne : ∀ c ∈ M, c ≠ [])
    (hclosed : ∀ c ∈ M, ∀ l ∈ c, l.1 ∈ qlist.map Prod.snd)
    (hnoteval : ¬ evalQList qlist (fun _ => false) M) :
    ¬ (buildGadgetFormula (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) qsE qsU φ₁ φ₂ ψ₁ ψ₂ qlist M).Models
      B := by
  set K := gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂
  have hltφ₁ : ∀ z ∈ φ₁.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltφ₂ : ∀ z ∈ φ₂.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltψ₁ : ∀ z ∈ ψ₁.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltψ₂ : ∀ z ∈ ψ₂.freeVars, z < K := fun z hz => by
    have := PEFFormula.lt_varBound_of_mem_freeVars hz; dsimp only [K, gadgetWidth]; omega
  have hltqsE : ∀ q ∈ qsE, q.2 < K := fun q hq => by
    have := lt_prefixVarBound_of_mem hq; dsimp only [K, gadgetWidth]; omega
  have hltqsU : ∀ q ∈ qsU, q.2 < K := fun q hq => by
    have := lt_prefixVarBound_of_mem hq; dsimp only [K, gadgetWidth]; omega
  have haux : ∀ (rem : ℕ) (k : ℕ) (hk : k + rem = qlist.length)
      (σ : ℕ → Bool) (ρ : ℕ → B),
        (∀ j (hj : j < k),
          let isEx := (qlist[j]'(by omega)).1
          let v := (qlist[j]'(by omega)).2
          (∀ j' (hj' : j' < k), j < j' → (qlist[j']'(by omega)).2 ≠ v) →
          if isEx then
            ¬ ((if !σ v then φ₁ else φ₂).rename (blockShift K j)).Realize B ρ
          else
            ¬ ((if !σ v then ψ₁ else ψ₂).rename (blockShift K j)).Realize B ρ) →
        ¬ evalQList (qlist.drop k) σ M →
        ¬ (applyPrefix
          ((qlist.zipIdx.drop k).flatMap fun e => shiftPrefix K e.2 (if e.1.1 then qsE else qsU))
          (buildGadgetMatrix K φ₁ φ₂ ψ₁ ψ₂ qlist M)).Realize B ρ := by
    intro rem
    induction rem with
    | zero =>
      intro k hk σ ρ hinv hnot
      have hk' : k = qlist.length := by omega
      subst hk'
      simp only [List.drop_length, evalQList, Bool.not_eq_true] at hnot
      have hdrop : qlist.zipIdx.drop qlist.length = [] := by simp
      simp only [hdrop, List.flatMap_nil, applyPrefix_nil]
      have hMmap : M.map (fun c => leftBigOr φ₁ (c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist))) ≠ [] :=
        by simpa using hMne
      rw [buildGadgetMatrix, realize_leftBigAnd hMmap]
      intro hreal
      have hex : ∃ c ∈ M, c.eval σ = false := by
        by_contra hall
        push Not at hall
        have htrue : M.eval σ = true := by
          simp only [CNF.eval, List.all_eq_true]
          intro c hc
          cases hce : c.eval σ
          · exact absurd hce (hall c hc)
          · rfl
        rw [htrue] at hnot
        exact Bool.noConfusion hnot
      obtain ⟨c, hc, hce⟩ := hex
      have hcReal := hreal _ (List.mem_map_of_mem hc)
      have hcMap : c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ qlist) ≠ [] := by simpa using hCne c hc
      rw [realize_leftBigOr hcMap] at hcReal
      obtain ⟨fl, hfl, hflReal⟩ := hcReal
      rw [List.mem_map] at hfl
      obtain ⟨l, hl, rfl⟩ := hfl
      have hle : Literal.eval σ l = false := by
        by_contra hlt
        have htrue : Literal.eval σ l = true := by
          cases h : Literal.eval σ l <;> simp_all
        have : c.eval σ = true := by
          simp only [Clause.eval, List.any_eq_true]
          exact ⟨l, hl, htrue⟩
        rw [this] at hce
        exact Bool.noConfusion hce
      exact not_realize_lit_of_inv_neg hinv (hclosed c hc l hl) hle hflReal
    | succ rem ih =>
      intro k hk σ ρ hinv hnot
      have hkl : k < qlist.length := by omega
      have hdrop_q : qlist.drop k = qlist[k] :: qlist.drop (k + 1) := List.drop_eq_getElem_cons hkl
      have hdrop_z : qlist.zipIdx.drop k = (qlist[k], k) :: qlist.zipIdx.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkl])]
        simp
      rw [hdrop_z, List.flatMap_cons, applyPrefix_append]
      rw [hdrop_q] at hnot
      cases hqk : qlist[k] with
      | mk isEx x =>
        rw [hqk] at hnot
        have hmem_k : (isEx, x) ∈ qlist := hqk ▸ List.getElem_mem hkl
        have hkeep : ∀ (qs : List (QKind × ℕ)) (hqs : ∀ q ∈ qs, q.2 < K) (b : Bool)
            (ρ' : ℕ → B)
            (hagree : ∀ v, v ∉ (shiftPrefix K k qs).map Prod.snd → ρ' v = ρ v)
            (hnew : if isEx then ¬ ((if !b then φ₁ else φ₂).rename (blockShift K k)).Realize B ρ'
              else ¬ ((if !b then ψ₁ else ψ₂).rename (blockShift K k)).Realize B ρ'),
            ∀ j (hj : j < k + 1),
              let isExj := (qlist[j]'(by omega)).1
              let vj := (qlist[j]'(by omega)).2
              (∀ j' (hj' : j' < k + 1), j < j' → (qlist[j']'(by omega)).2 ≠ vj) →
              if isExj then
                ¬ ((if !Function.update σ x b vj then φ₁ else φ₂).rename
                  (blockShift K j)).Realize B ρ'
              else
                ¬ ((if !Function.update σ x b vj then ψ₁ else ψ₂).rename
                  (blockShift K j)).Realize B ρ' := by
          intro qs hqs b ρ' hagree hnew j hj
          dsimp only
          intro hlast
          by_cases hjk : j = k
          · subst hjk
            simp only [hqk, Function.update_self]
            exact hnew
          · have hlt : j < k := by omega
            have hvne : (qlist[j]'(by omega)).2 ≠ x := by
              have := hlast k (Nat.lt_succ_self k) hlt
              exact Ne.symm (by simpa [hqk] using this)
            have hlast' : ∀ j' (hj' : j' < k), j < j' →
                (qlist[j']'(by omega)).2 ≠ (qlist[j]'(by omega)).2 :=
              fun j' hj' hlt' => hlast j' (Nat.lt_succ_of_lt hj') hlt'
            have hold := hinv j hlt hlast'
            simp only [Function.update_of_ne hvne]
            cases hje : (qlist[j]'(by omega)).1
            · simp only [hje, Bool.false_eq_true, ↓reduceIte] at hold ⊢
              have hltf : ∀ z ∈ (if !σ (qlist[j]'(by omega)).2 then ψ₁ else ψ₂).freeVars, z < K :=
                by split <;> assumption
              exact fun h => hold ((realize_rename_block_unchanged hltf hjk hqs hagree).mp h)
            · simp only [hje, ↓reduceIte] at hold ⊢
              have hltf : ∀ z ∈ (if !σ (qlist[j]'(by omega)).2 then φ₁ else φ₂).freeVars, z < K :=
                by split <;> assumption
              exact fun h => hold ((realize_rename_block_unchanged hltf hjk hqs hagree).mp h)
        cases isEx with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hclE, hnotE, _, _⟩ := hE ⟨x, hmem_k⟩
          simp only [evalQList, not_exists] at hnot
          refine not_realize_applyPrefix_shift_of_not_models hclE hnotE fun ρ' hagree hR => ?_
          simp only [PEFFormula.rename_and, PEFFormula.realize_and]
          constructor
          · by_contra hnot1
            exact ih (k + 1) (by omega) (Function.update σ x false) ρ'
              (hkeep qsE hltqsE false ρ' hagree hnot1) (hnot false) hR
          · by_contra hnot2
            exact ih (k + 1) (by omega) (Function.update σ x true) ρ'
              (hkeep qsE hltqsE true ρ' hagree hnot2) (hnot true) hR
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hclU, _, hnotψ₁, hnotψ₂⟩ := hU ⟨x, hmem_k⟩
          simp only [evalQList, not_forall] at hnot
          obtain ⟨b, hb⟩ := hnot
          have hclb : (applyPrefix qsU (if !b then ψ₁ else ψ₂)).Closed := by
            rw [closed_applyPrefix_iff] at hclU ⊢
            intro z hz
            apply hclU
            cases b <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                PEFFormula.freeVars_or, Finset.mem_union] at hz ⊢
            · exact Or.inl hz
            · exact Or.inr hz
          have hnotb : ¬ (applyPrefix qsU (if !b then ψ₁ else ψ₂)).Models B := by
            cases b <;> simpa using ‹_›
          refine not_realize_applyPrefix_shift_of_not_models hclb hnotb fun ρ' hagree hR => ?_
          by_contra hnotg
          exact ih (k + 1) (by omega) (Function.update σ x b) ρ'
            (hkeep qsU hltqsU b ρ' hagree hnotg) hb hR
  intro hmod
  let ρ₀ : ℕ → B := fun _ => Classical.arbitrary B
  have h := hmod ρ₀
  exact haux qlist.length 0 (Nat.zero_add _) (fun _ => false) ρ₀
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) hnoteval
    (by simpa [buildGadgetFormula, buildGadgetPrefix] using h)

end GadgetTranslation

section GadgetPolyTime

open Turing.MultiTapeTM

variable {L : Language.{0, 0}} (v : Vocabulary L)

private theorem polyTime_congr_g {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext hfg
  rwa [← heq]

/-- Flattening `(∃ x, ∀ y)` rounds into a `List (Bool × ℕ)` is computable in polynomial time. -/
theorem computableInPolyTime_roundsToQList :
    ComputableInPolyTime (fun x : PrenexCNF => roundsToQList x.rounds)
      encPrenexCNF (encList (encPair encBool encNat)) := by
  have hrounds : ComputableInPolyTime PrenexCNF.rounds encPrenexCNF
      (encList (encPair encNat encNat)) := by fun_prop
  unfold roundsToQList
  have hf : ComputableInPolyTime
      (fun p : Bool × (ℕ × ℕ) => [(true, p.2.1), (false, p.2.2)])
      (encPair encBool (encPair encNat encNat)) (encList (encPair encBool encNat)) := by
    fun_prop
  exact ComputableInPolyTime.flatMapWith hf (ComputableInPolyTime.const false) hrounds

private theorem computableInPolyTime_renameToken_const (K : ℕ) (t : PEFToken) :
    ComputableInPolyTime (fun idx : ℕ => renameToken (blockShift K idx) t)
      encUnary encPEFToken := by
  have hshift (j : ℕ) :
      ComputableInPolyTime (fun idx : ℕ => blockShift K idx j) encUnary encNat := by
    have hu : ComputableInPolyTime (fun idx : ℕ => blockShift K idx j) encUnary encUnary := by
      unfold blockShift
      fun_prop
    exact ComputableInPolyTime.unary_to_binary.comp hu
  rcases t with ⟨k, payload, args⟩
  cases k with
  | rel =>
    have hargs : ComputableInPolyTime (fun idx : ℕ => args.map (blockShift K idx))
        encUnary (encList encNat) :=
      ComputableInPolyTime.mapConst args fun j _ => hshift j
    change ComputableInPolyTime
      (fun idx : ℕ => (PEFKind.rel, payload, args.map (blockShift K idx))) encUnary encPEFToken
    exact (ComputableInPolyTime.const PEFKind.rel).prod
      ((ComputableInPolyTime.const payload).prod hargs)
  | and =>
    exact ComputableInPolyTime.const (PEFKind.and, 0, [])
  | or =>
    exact ComputableInPolyTime.const (PEFKind.or, 0, [])
  | all =>
    change ComputableInPolyTime
      (fun idx : ℕ => (PEFKind.all, blockShift K idx payload, ([] : List ℕ))) encUnary encPEFToken
    exact (ComputableInPolyTime.const PEFKind.all).prod
      ((hshift payload).prod (ComputableInPolyTime.const []))
  | ex =>
    change ComputableInPolyTime
      (fun idx : ℕ => (PEFKind.ex, blockShift K idx payload, ([] : List ℕ))) encUnary encPEFToken
    exact (ComputableInPolyTime.const PEFKind.ex).prod
      ((hshift payload).prod (ComputableInPolyTime.const []))

private theorem computableInPolyTime_renameFormulaTokens (K : ℕ) (φ : PEFFormula L) :
    ComputableInPolyTime (fun idx : ℕ => (φ.rename (blockShift K idx)).tokens v)
      encUnary (encList encPEFToken) :=
  polyTime_congr_g
    (ComputableInPolyTime.mapConst (φ.tokens v) fun t _ =>
      computableInPolyTime_renameToken_const K t)
    fun idx => (PEFFormula.tokens_rename v (blockShift K idx) φ).symm

private theorem computableInPolyTime_shiftPrefixTokens (K : ℕ) (qs : List (QKind × ℕ)) :
    ComputableInPolyTime
      (fun idx : ℕ => (shiftPrefix K idx qs).map
        fun q => (match q.1 with | .all => PEFKind.all | .ex => PEFKind.ex, q.2, ([] : List ℕ)))
      encUnary (encList encPEFToken) := by
  have hshift (j : ℕ) :
      ComputableInPolyTime (fun idx : ℕ => blockShift K idx j) encUnary encNat := by
    have hu : ComputableInPolyTime (fun idx : ℕ => blockShift K idx j) encUnary encUnary := by
      unfold blockShift
      fun_prop
    exact ComputableInPolyTime.unary_to_binary.comp hu
  refine polyTime_congr_g
    (ComputableInPolyTime.mapConst qs fun q _ =>
      (ComputableInPolyTime.const (match q.1 with | .all => PEFKind.all | .ex => PEFKind.ex)).prod
        ((hshift q.2).prod (ComputableInPolyTime.const [])))
    fun idx => by simp [shiftPrefix]

/-- Token-level gadget formula compilation is computable in polynomial time. -/
theorem computableInPolyTime_tokens_buildGadgetFormula (K : ℕ)
    (qsE qsU : List (QKind × ℕ)) (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L) :
    ComputableInPolyTime
      (fun p : List (Bool × ℕ) × CNF ℕ =>
        if p.2.isEmpty || p.2.any List.isEmpty then
          ([] : List PEFToken)
        else
          (buildGadgetFormula K qsE qsU φ₁ φ₂ ψ₁ ψ₂ p.1 p.2).tokens v)
      (encPair (encList (encPair encBool encNat)) (encCNFOver encNat)) (encList encPEFToken) := by
  set encQ := encList (encPair encBool encNat)
  set encIn := encPair encQ (encCNFOver encNat)
  have hq : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.1) encIn encQ :=
    ComputableInPolyTime.fst encQ (encCNFOver encNat)
  have hM : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.2)
      encIn (encCNFOver encNat) :=
    ComputableInPolyTime.snd encQ (encCNFOver encNat)
  have hprefElem : ComputableInPolyTime
      (fun e : (Bool × ℕ) × ℕ =>
        (shiftPrefix K e.2 (if e.1.1 then qsE else qsU)).map
          fun q => (match q.1 with | .all => PEFKind.all | .ex => PEFKind.ex, q.2, ([] : List ℕ)))
      (encPair (encPair encBool encNat) encUnary) (encList encPEFToken) := by
    have hE := (computableInPolyTime_shiftPrefixTokens K qsE).comp
      (ComputableInPolyTime.snd (encPair encBool encNat) encUnary)
    have hU := (computableInPolyTime_shiftPrefixTokens K qsU).comp
      (ComputableInPolyTime.snd (encPair encBool encNat) encUnary)
    have hb : ComputableInPolyTime (fun e : (Bool × ℕ) × ℕ => e.1.1)
        (encPair (encPair encBool encNat) encUnary) encBool :=
      (ComputableInPolyTime.fst encBool encNat).comp
        (ComputableInPolyTime.fst (encPair encBool encNat) encUnary)
    exact polyTime_congr_g (hb.ite hE hU) fun e => by cases e.1.1 <;> rfl
  have hpref : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × CNF ℕ =>
        (buildGadgetPrefix K qsE qsU p.1).map
          fun q => (match q.1 with | .all => PEFKind.all | .ex => PEFKind.ex, q.2, ([] : List ℕ)))
      encIn (encList encPEFToken) := by
    have hzip : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.1.zipIdx)
        encIn (encList (encPair (encPair encBool encNat) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encPair encBool encNat)).comp hq
    have hfstep : ComputableInPolyTime
        (fun e : Bool × ((Bool × ℕ) × ℕ) =>
          (shiftPrefix K e.2.2 (if e.2.1.1 then qsE else qsU)).map
            fun q => (match q.1 with | .all => PEFKind.all | .ex => PEFKind.ex, q.2, ([] : List ℕ)))
        (encPair encBool (encPair (encPair encBool encNat) encUnary)) (encList encPEFToken) :=
      polyTime_congr_g (hprefElem.comp (ComputableInPolyTime.snd encBool _)) fun _ => rfl
    have hf := ComputableInPolyTime.flatMapWith hfstep (ComputableInPolyTime.const false) hzip
    exact polyTime_congr_g hf fun p => by
      simp [buildGadgetPrefix, List.map_flatMap]
  have hfind : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × (ℕ × Bool) => findLastBinder p.1 p.2.1)
      (encPair encQ (encPair encNat encBool))
      (encOption (encPair (encPair encBool encNat) encUnary)) := by
    unfold findLastBinder
    have hrev : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (ℕ × Bool) => p.1.zipIdx.reverse)
        (encPair encQ (encPair encNat encBool))
        (encList (encPair (encPair encBool encNat) encUnary)) :=
      (ComputableInPolyTime.listReverse _).comp
        ((ComputableInPolyTime.zipIdx _).comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.findWithInput hrev ?_
    set encA := encPair encQ (encPair encNat encBool)
    set encB := encPair (encPair encBool encNat) encUnary
    have h1 : ComputableInPolyTime
        (fun p : (List (Bool × ℕ) × (ℕ × Bool)) × ((Bool × ℕ) × ℕ) => p.2.1.2)
        (encPair encA encB) encNat :=
      (ComputableInPolyTime.snd encBool encNat).comp
        ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.snd encA encB))
    have h2 : ComputableInPolyTime
        (fun p : (List (Bool × ℕ) × (ℕ × Bool)) × ((Bool × ℕ) × ℕ) => p.1.2.1)
        (encPair encA encB) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp
        ((ComputableInPolyTime.snd encQ _).comp (ComputableInPolyTime.fst encA encB))
    exact polyTime_congr_g (ComputableInPolyTime.decide_eq' h1 h2) fun p => by
      by_cases h : p.2.1.2 = p.1.2.1 <;> simp [h]
  have hlit : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × (ℕ × Bool) =>
        (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1 p.2).tokens v)
      (encPair encQ (encPair encNat encBool)) (encList encPEFToken) := by
    set encQL := encPair encQ (encPair encNat encBool)
    have hsome : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (ℕ × Bool) => (findLastBinder p.1 p.2.1).isSome)
        encQL encBool := by fun_prop
    have hget : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (ℕ × Bool) =>
          (findLastBinder p.1 p.2.1).getD ((true, 0), 0))
        encQL (encPair (encPair encBool encNat) encUnary) := by fun_prop
    have hisEx : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (ℕ × Bool) =>
          ((findLastBinder p.1 p.2.1).getD ((true, 0), 0)).1.1) encQL encBool := by fun_prop
    have hidx : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (ℕ × Bool) =>
          ((findLastBinder p.1 p.2.1).getD ((true, 0), 0)).2) encQL encUnary := by fun_prop
    have hpol : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (ℕ × Bool) => p.2.2) encQL encBool := by fun_prop
    have hφ1 := (computableInPolyTime_renameFormulaTokens v K φ₁).comp hidx
    have hφ2 := (computableInPolyTime_renameFormulaTokens v K φ₂).comp hidx
    have hψ1 := (computableInPolyTime_renameFormulaTokens v K ψ₁).comp hidx
    have hψ2 := (computableInPolyTime_renameFormulaTokens v K ψ₂).comp hidx
    have hbody := hsome.ite
      (hisEx.ite (hpol.ite hφ1 hφ2) (hpol.ite hψ1 hψ2))
      (ComputableInPolyTime.const (φ₁.tokens v))
    exact polyTime_congr_g hbody fun p => by
      cases hf : findLastBinder p.1 p.2.1 with
      | none => simp [litToGadget, hf]
      | some e =>
        rcases e with ⟨⟨b, x⟩, idx⟩
        cases b <;> cases hp : p.2.2 <;> simp [litToGadget, hf, hp]
  have hclause : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × Clause ℕ =>
        List.replicate (p.2.length - 1) (PEFKind.or, 0, []) ++
          p.2.flatMap fun l => (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1 l).tokens v)
      (encPair encQ (encClause encNat)) (encList encPEFToken) := by
    set encQC := encPair encQ (encClause encNat)
    have hlen : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × Clause ℕ => p.2.length - 1) encQC encUnary := by
      have hl : ComputableInPolyTime (fun p : List (Bool × ℕ) × Clause ℕ => p.2.length)
          encQC encUnary :=
        (ComputableInPolyTime.length_list _).comp (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.unary_sub' hl (ComputableInPolyTime.const 1)
    have hrep : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × Clause ℕ =>
          List.replicate (p.2.length - 1) (PEFKind.or, 0, [])) encQC (encList encPEFToken) :=
      ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const (PEFKind.or, 0, []))
    have hflat : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × Clause ℕ =>
          p.2.flatMap fun l => (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1 l).tokens v)
        encQC (encList encPEFToken) :=
      ComputableInPolyTime.flatMapWith hlit (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.listAppend encPEFToken).comp (hrep.prod hflat)
  have hmat : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × CNF ℕ =>
        List.replicate (p.2.length - 1) (PEFKind.and, 0, []) ++
          p.2.flatMap fun c =>
            List.replicate (c.length - 1) (PEFKind.or, 0, []) ++
              c.flatMap fun l => (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1 l).tokens v)
      encIn (encList encPEFToken) := by
    have hlen : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.2.length - 1)
        encIn encUnary := by
      have hl : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.2.length)
          encIn encUnary :=
        (ComputableInPolyTime.length_list _).comp hM
      exact ComputableInPolyTime.unary_sub' hl (ComputableInPolyTime.const 1)
    have hrep : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × CNF ℕ =>
          List.replicate (p.2.length - 1) (PEFKind.and, 0, [])) encIn (encList encPEFToken) :=
      ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const (PEFKind.and, 0, []))
    have hflat : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × CNF ℕ =>
          p.2.flatMap fun c =>
            List.replicate (c.length - 1) (PEFKind.or, 0, []) ++
              c.flatMap fun l => (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1 l).tokens v)
        encIn (encList encPEFToken) :=
      ComputableInPolyTime.flatMapWith hclause hq hM
    exact (ComputableInPolyTime.listAppend encPEFToken).comp (hrep.prod hflat)
  have hguard : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × CNF ℕ => p.2.isEmpty || p.2.any List.isEmpty) encIn encBool := by
    have h1 : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.2.isEmpty)
        encIn encBool := (ComputableInPolyTime.listIsEmpty' _).comp hM
    have h2 : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.2.any List.isEmpty)
        encIn encBool :=
      ComputableInPolyTime.anyWithEncoding (encA := encClause encNat) (encL := encCNFOver encNat)
        ((ComputableInPolyTime.listIsEmpty' _).comp (ComputableInPolyTime.snd encBool _))
        (ComputableInPolyTime.const false) hM
    exact ComputableInPolyTime.bool_or' h1 h2
  have hfull := hguard.ite (ComputableInPolyTime.const ([] : List PEFToken))
    ((ComputableInPolyTime.listAppend encPEFToken).comp (hpref.prod hmat))
  exact polyTime_congr_g hfull fun p => by
    cases hg : (p.2.isEmpty || p.2.any List.isEmpty) with
    | true => simp
    | false =>
      simp only [Bool.or_eq_false_iff, List.isEmpty_eq_false_iff, List.any_eq_false] at hg
      obtain ⟨hMne, hCne⟩ := hg
      have hMmap : p.2.map (fun c => leftBigOr φ₁ (c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1))) ≠ [] :=
        by simpa using hMne
      simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, buildGadgetFormula,
        tokens_applyPrefix, buildGadgetMatrix, tokens_leftBigAnd v hMmap, List.length_map,
        List.flatMap_map]
      congr 2
      apply List.flatMap_congr
      intro c hc
      have hcn : c ≠ [] := by
        have := hCne c hc
        simpa [List.isEmpty_eq_false_iff] using this
      have hcMap : c.map (litToGadget K φ₁ φ₂ ψ₁ ψ₂ p.1) ≠ [] := by simpa using hcn
      rw [tokens_leftBigOr v hcMap, List.length_map, List.flatMap_map]

end GadgetPolyTime

end Papers.arxiv_2408_13840
