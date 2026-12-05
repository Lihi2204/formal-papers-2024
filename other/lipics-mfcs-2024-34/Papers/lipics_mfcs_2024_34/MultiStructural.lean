module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2024_34.QuantifierNumber
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Multi-Structural Games and Parallel Play

This module formalizes pebbled structures, matching pairs, multi-structural (MS) games,
Spoiler strategies and patterns (Definition 3), Observation 2 (discarding unmatched boards),
Lemma 4 (pattern equivalence with prenex separating formulas), Theorem 1 (Fundamental Theorem
of MS Games), Lemma 5 (Parallel Play Lemma), and Lemma 6 (Generalized Parallel Play Lemma).
-/

public section

universe u v w

open FirstOrder Language Structure

namespace Papers.lipics_mfcs_2024_34

/-! ### Relational vocabularies with constants -/

/-- A first-order vocabulary has no function symbols of positive arity (only relations and
constants). -/
@[expose] def HasNoPositiveArityFunctions (L : Language.{u, v}) : Prop :=
  ∀ n : ℕ, IsEmpty (L.Functions (n + 1))

/-! ### Pebbled structures and matching pairs -/

/-- A pebbled `L`-structure with `k` pebbles on a nonempty carrier. -/
structure PebbledStructure (L : Language.{u, v}) (k : ℕ) where
  /-- The underlying domain of the structure. -/
  Carrier : Type w
  /-- The `L`-structure interpretation on `Carrier`. -/
  str : L.Structure Carrier
  /-- Nonemptiness of the domain (needed so players can always place pebbles). -/
  nonempty : Nonempty Carrier
  /-- The `k` placed pebbles. -/
  pebbles : Fin k → Carrier

attribute [instance] PebbledStructure.str PebbledStructure.nonempty

namespace PebbledStructure

variable {L : Language.{u, v}}

/-- Place a new pebble `a` on a pebbled structure, appending it as pebble `Fin.last k`. -/
@[expose] def addPebble {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.Carrier) :
    PebbledStructure.{u, v, w} L (k + 1) where
  Carrier := A.Carrier
  str := A.str
  nonempty := A.nonempty
  pebbles := Fin.snoc A.pebbles a

/-- Forget the last pebble of a `(k + 1)`-pebbled structure. -/
@[expose] def dropPebble {k : ℕ} (A : PebbledStructure.{u, v, w} L (k + 1)) :
    PebbledStructure.{u, v, w} L k where
  Carrier := A.Carrier
  str := A.str
  nonempty := A.nonempty
  pebbles := Fin.init A.pebbles

/-- Reindex (or restrict) pebbles along a map `ι : Fin k → Fin k'`. -/
@[expose] def restrict {k k' : ℕ} (ι : Fin k → Fin k') (A : PebbledStructure.{u, v, w} L k') :
    PebbledStructure.{u, v, w} L k where
  Carrier := A.Carrier
  str := A.str
  nonempty := A.nonempty
  pebbles := A.pebbles ∘ ι

@[simp] theorem pebbles_addPebble_castSucc {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) (i : Fin k) : (A.addPebble a).pebbles i.castSucc = A.pebbles i := by
  simp [addPebble]

@[simp] theorem pebbles_addPebble_last {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) : (A.addPebble a).pebbles (Fin.last k) = a := by
  simp [addPebble]

@[simp] theorem pebbles_dropPebble {k : ℕ} (A : PebbledStructure.{u, v, w} L (k + 1)) :
    A.dropPebble.pebbles = Fin.init A.pebbles := rfl

@[simp] theorem pebbles_restrict {k k' : ℕ} (ι : Fin k → Fin k')
    (A : PebbledStructure.{u, v, w} L k') :
    (A.restrict ι).pebbles = A.pebbles ∘ ι := rfl

@[simp] theorem dropPebble_addPebble {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) : (A.addPebble a).dropPebble = A := by
  cases A
  simp only [dropPebble, addPebble, Fin.init_snoc]

@[simp] theorem restrict_castSucc_addPebble {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) : (A.addPebble a).restrict Fin.castSucc = A := by
  cases A with
  | mk C s ne p =>
    exact congrArg (PebbledStructure.mk C s ne) (funext fun i => by
      simp [addPebble])

theorem eq_of_addPebble_eq {k : ℕ} {A B : PebbledStructure.{u, v, w} L k}
    {a : A.Carrier} {b : B.Carrier} (h : A.addPebble a = B.addPebble b) : A = B := by
  have h' := congrArg dropPebble h
  simpa only [dropPebble_addPebble] using h'

/-- Evaluate either a constant symbol of `L` or a pebble index in `A`. -/
@[expose] def eval {k : ℕ} (A : PebbledStructure.{u, v, w} L k) :
    L.Constants ⊕ Fin k → A.Carrier
  | .inl c => funMap c Fin.elim0
  | .inr i => A.pebbles i

@[simp] theorem eval_inl {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (c : L.Constants) :
    A.eval (.inl c) = funMap c Fin.elim0 := rfl

@[simp] theorem eval_inr {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (i : Fin k) :
    A.eval (.inr i) = A.pebbles i := rfl

theorem eval_addPebble_castSucc_apply {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) (i : Fin k) :
    (A.addPebble a).eval (.inr i.castSucc) = A.pebbles i :=
  pebbles_addPebble_castSucc A a i

theorem eval_addPebble_last_apply {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) :
    (A.addPebble a).eval (.inr (Fin.last k)) = a :=
  pebbles_addPebble_last A a

/-- Two pebbled structures form a matching pair when the correspondence between their constants
and identically indexed pebbles is a partial isomorphism on the induced substructures. -/
structure IsMatchingPair {k : ℕ} (A B : PebbledStructure.{u, v, w} L k) : Prop where
  /-- Constants and pebbles coincide in `A` iff they coincide in `B`. -/
  eq_iff : ∀ x y : L.Constants ⊕ Fin k, A.eval x = A.eval y ↔ B.eval x = B.eval y
  /-- Every relation holds on constants and pebbles in `A` iff it holds in `B`. -/
  relMap_iff : ∀ {l} (R : L.Relations l) (f : Fin l → L.Constants ⊕ Fin k),
    RelMap R (A.eval ∘ f) ↔ RelMap R (B.eval ∘ f)

theorem IsMatchingPair.refl {k : ℕ} (A : PebbledStructure.{u, v, w} L k) :
    IsMatchingPair A A :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem IsMatchingPair.symm {k : ℕ} {A B : PebbledStructure.{u, v, w} L k}
    (h : IsMatchingPair A B) : IsMatchingPair B A :=
  ⟨fun x y => (h.eq_iff x y).symm, fun R f => (h.relMap_iff R f).symm⟩

theorem IsMatchingPair.trans {k : ℕ} {A B C : PebbledStructure.{u, v, w} L k}
    (h₁ : IsMatchingPair A B) (h₂ : IsMatchingPair B C) : IsMatchingPair A C :=
  ⟨fun x y => (h₁.eq_iff x y).trans (h₂.eq_iff x y),
    fun R f => (h₁.relMap_iff R f).trans (h₂.relMap_iff R f)⟩

theorem IsMatchingPair.restrict {k k' : ℕ} (ι : Fin k → Fin k')
    {A B : PebbledStructure.{u, v, w} L k'} (h : IsMatchingPair A B) :
    IsMatchingPair (A.restrict ι) (B.restrict ι) := by
  let mapIdx : L.Constants ⊕ Fin k → L.Constants ⊕ Fin k' := Sum.map id ι
  have hevalA : ∀ x, (A.restrict ι).eval x = A.eval (mapIdx x) := by
    rintro (c | i) <;> rfl
  have hevalB : ∀ x, (B.restrict ι).eval x = B.eval (mapIdx x) := by
    rintro (c | i) <;> rfl
  refine ⟨fun x y => ?_, fun R f => ?_⟩
  · rw [hevalA, hevalA, hevalB, hevalB]
    exact h.eq_iff (mapIdx x) (mapIdx y)
  · have hA : (A.restrict ι).eval ∘ f = A.eval ∘ (mapIdx ∘ f) := funext fun i => hevalA (f i)
    have hB : (B.restrict ι).eval ∘ f = B.eval ∘ (mapIdx ∘ f) := funext fun i => hevalB (f i)
    rw [hA, hB]
    exact h.relMap_iff R (mapIdx ∘ f)

theorem IsMatchingPair.of_addPebble {k : ℕ} {A B : PebbledStructure.{u, v, w} L k}
    {a : A.Carrier} {b : B.Carrier}
    (h : IsMatchingPair (A.addPebble a) (B.addPebble b)) : IsMatchingPair A B := by
  have h' := h.restrict Fin.castSucc
  rwa [restrict_castSucc_addPebble, restrict_castSucc_addPebble] at h'

/-! ### Atomic types and quantifier-free formulas -/

/-- Index of an atomic formula over constants and `k` bound variables. -/
abbrev ConstAtomicIndex (L : Language.{u, v}) (k : ℕ) : Type (max u v) :=
  ((L.Constants ⊕ Fin k) × (L.Constants ⊕ Fin k)) ⊕
    Σ R : Σ l, L.Relations l, Fin R.1 → (L.Constants ⊕ Fin k)

instance ConstAtomicIndex.finite [Finite L.Constants] [Finite (Σ l, L.Relations l)] (k : ℕ) :
    Finite (ConstAtomicIndex L k) := by
  have : Finite (L.Constants ⊕ Fin k) := inferInstance
  have : Finite ((L.Constants ⊕ Fin k) × (L.Constants ⊕ Fin k)) := inferInstance
  have : Finite (Σ R : Σ l, L.Relations l, Fin R.1 → (L.Constants ⊕ Fin k)) := inferInstance
  exact inferInstanceAs (Finite (_ ⊕ _))

/-- Convert a constant-or-variable index into a term in `Empty ⊕ Fin k`. -/
def idxToTerm {k : ℕ} : L.Constants ⊕ Fin k → L.Term (Empty ⊕ Fin k)
  | .inl c => .func c Fin.elim0
  | .inr i => .var (.inr i)

theorem realize_idxToTerm {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (x : L.Constants ⊕ Fin k) :
    (idxToTerm x).realize (Sum.elim default A.pebbles) = A.eval x := by
  cases x with
  | inl c =>
    rw [idxToTerm, Term.realize_func, eval_inl]
    congr 1
    funext i
    exact i.elim0
  | inr i =>
    rw [idxToTerm, Term.realize_var, eval_inr]
    rfl

/-- Extract the constant or variable index of a term when `L` has no positive-arity functions. -/
def termToIdx {k : ℕ} (hL : HasNoPositiveArityFunctions L) :
    L.Term (Empty ⊕ Fin k) → L.Constants ⊕ Fin k
  | .var (.inl e) => e.elim
  | .var (.inr i) => .inr i
  | .func (l := 0) c _ => .inl c
  | .func (l := n + 1) f _ => (hL n).elim f

theorem realize_term_eq_eval {k : ℕ} (hL : HasNoPositiveArityFunctions L)
    (A : PebbledStructure.{u, v, w} L k) (t : L.Term (Empty ⊕ Fin k)) :
    t.realize (Sum.elim default A.pebbles) = A.eval (termToIdx hL t) := by
  cases t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · rw [Term.realize_var, termToIdx, eval_inr]; rfl
  | func f ts =>
    rename_i l
    cases l with
    | zero =>
      rw [Term.realize_func, termToIdx, eval_inl]
      congr 1
      funext i
      exact i.elim0
    | succ n => exact (hL n).elim f

/-- The atomic formula indexed by `i : ConstAtomicIndex L k`. -/
def ConstAtomicIndex.formula {k : ℕ} : ConstAtomicIndex L k → L.BoundedFormula Empty k
  | .inl (x, y) => .equal (idxToTerm x) (idxToTerm y)
  | .inr ⟨⟨_, R⟩, f⟩ => .rel R (fun i => idxToTerm (f i))

/-- Whether the atomic fact indexed by `i` holds in `A`. -/
def ConstAtomicIndex.Holds {k : ℕ} (A : PebbledStructure.{u, v, w} L k) :
    ConstAtomicIndex L k → Prop
  | .inl (x, y) => A.eval x = A.eval y
  | .inr ⟨⟨_, R⟩, f⟩ => RelMap R (A.eval ∘ f)

theorem ConstAtomicIndex.isQF_formula {k : ℕ} (i : ConstAtomicIndex L k) :
    i.formula.IsQF := by
  rcases i with ⟨x, y⟩ | ⟨⟨_, R⟩, f⟩
  · rw [ConstAtomicIndex.formula]; exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · rw [ConstAtomicIndex.formula]; exact (BoundedFormula.IsAtomic.rel _ _).isQF

theorem ConstAtomicIndex.realize_formula {k : ℕ} (i : ConstAtomicIndex L k)
    (A : PebbledStructure.{u, v, w} L k) :
    i.formula.Realize default A.pebbles ↔ i.Holds A := by
  rcases i with ⟨x, y⟩ | ⟨⟨_, R⟩, f⟩
  · rw [ConstAtomicIndex.formula, ConstAtomicIndex.Holds, BoundedFormula.Realize,
      realize_idxToTerm, realize_idxToTerm]
  · rw [ConstAtomicIndex.formula, ConstAtomicIndex.Holds, BoundedFormula.Realize]
    have hcomp : (fun j => (idxToTerm (f j)).realize (Sum.elim default A.pebbles)) =
        A.eval ∘ f := funext fun j => realize_idxToTerm A (f j)
    rw [hcomp]

/-- The atomic type of a pebbled structure. -/
def atomicType {k : ℕ} (A : PebbledStructure.{u, v, w} L k) : Set (ConstAtomicIndex L k) :=
  { i | i.Holds A }

theorem isMatchingPair_iff_atomicType_eq {k : ℕ} {A B : PebbledStructure.{u, v, w} L k} :
    IsMatchingPair A B ↔ A.atomicType = B.atomicType := by
  constructor
  · intro h
    ext i
    rcases i with ⟨x, y⟩ | ⟨⟨_, R⟩, f⟩
    · exact h.eq_iff x y
    · exact h.relMap_iff R f
  · intro h
    refine ⟨fun x y => ?_, fun R f => ?_⟩
    · exact Set.ext_iff.1 h (.inl (x, y))
    · exact Set.ext_iff.1 h (.inr ⟨⟨_, R⟩, f⟩)

/-- Matching pairs satisfy the exact same quantifier-free formulas (when `L` has no positive-arity
function symbols). -/
theorem IsMatchingPair.realize_iff_of_isQF {k : ℕ} (hL : HasNoPositiveArityFunctions L)
    {A B : PebbledStructure.{u, v, w} L k} (h : IsMatchingPair A B)
    {φ : L.BoundedFormula Empty k} (hqf : φ.IsQF) :
    φ.Realize default A.pebbles ↔ φ.Realize default B.pebbles := by
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      change t₁.realize (Sum.elim default A.pebbles) = t₂.realize (Sum.elim default A.pebbles) ↔
        t₁.realize (Sum.elim default B.pebbles) = t₂.realize (Sum.elim default B.pebbles)
      rw [realize_term_eq_eval hL, realize_term_eq_eval hL,
        realize_term_eq_eval hL, realize_term_eq_eval hL]
      exact h.eq_iff _ _
    | rel R ts =>
      change RelMap R (fun i => (ts i).realize (Sum.elim default A.pebbles)) ↔
        RelMap R (fun i => (ts i).realize (Sum.elim default B.pebbles))
      have hA : (fun i => (ts i).realize (Sum.elim default A.pebbles)) =
          A.eval ∘ (fun i => termToIdx hL (ts i)) :=
        funext fun i => realize_term_eq_eval hL A (ts i)
      have hB : (fun i => (ts i).realize (Sum.elim default B.pebbles)) =
          B.eval ∘ (fun i => termToIdx hL (ts i)) :=
        funext fun i => realize_term_eq_eval hL B (ts i)
      rw [hA, hB]
      exact h.relMap_iff R _
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr ih₁ ih₂

private theorem isQF_foldr_inf {k : ℕ} {l : List (L.BoundedFormula Empty k)}
    (h : ∀ φ ∈ l, φ.IsQF) : (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | cons φ l ih =>
    rw [List.foldr_cons]
    exact (h φ List.mem_cons_self).inf (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

private theorem isQF_foldr_sup {k : ℕ} {l : List (L.BoundedFormula Empty k)}
    (h : ∀ φ ∈ l, φ.IsQF) : (l.foldr (· ⊔ ·) ⊥).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum
  | cons φ l ih =>
    rw [List.foldr_cons]
    exact (h φ List.mem_cons_self).sup (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem isQF_iInf {β : Type*} [Finite β] {k : ℕ} {f : β → L.BoundedFormula Empty k}
    (h : ∀ b, (f b).IsQF) : (BoundedFormula.iInf f).IsQF := by
  unfold BoundedFormula.iInf
  refine isQF_foldr_inf fun φ hφ => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
  exact h b

theorem isQF_iSup {β : Type*} [Finite β] {k : ℕ} {f : β → L.BoundedFormula Empty k}
    (h : ∀ b, (f b).IsQF) : (BoundedFormula.iSup f).IsQF := by
  unfold BoundedFormula.iSup
  refine isQF_foldr_sup fun φ hφ => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
  exact h b

/-- The quantifier-free defining formula of an atomic type `T`. -/
noncomputable def constAtomicDiagram [Finite L.Constants] [Finite (Σ l, L.Relations l)] {k : ℕ}
    (T : Set (ConstAtomicIndex L k)) : L.BoundedFormula Empty k :=
  BoundedFormula.iInf fun i : ConstAtomicIndex L k =>
    @ite _ (i ∈ T) (Classical.propDecidable _) i.formula i.formula.not

theorem isQF_constAtomicDiagram [Finite L.Constants] [Finite (Σ l, L.Relations l)] {k : ℕ}
    (T : Set (ConstAtomicIndex L k)) : (constAtomicDiagram T).IsQF := by
  classical
  refine isQF_iInf fun i => ?_
  by_cases hi : i ∈ T
  · simp [hi, i.isQF_formula]
  · simp [hi, i.isQF_formula.not]

theorem realize_constAtomicDiagram [Finite L.Constants] [Finite (Σ l, L.Relations l)] {k : ℕ}
    (T : Set (ConstAtomicIndex L k)) (A : PebbledStructure.{u, v, w} L k) :
    (constAtomicDiagram T).Realize default A.pebbles ↔ A.atomicType = T := by
  classical
  simp only [constAtomicDiagram, BoundedFormula.realize_iInf, Set.ext_iff, atomicType,
    Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T
  · simp [hi, i.realize_formula]
  · simp [hi, i.realize_formula]

end PebbledStructure

/-! ### Separating formulas and Multi-Structural (MS) games -/

variable {L : Language.{u, v}}

/-- A bounded formula `φ` separates two sets `𝒜, ℬ` of `k`-pebbled structures if every board in
`𝒜` satisfies `φ` and no board in `ℬ` satisfies `φ`. -/
@[expose] def Separates {k : ℕ} (φ : L.BoundedFormula Empty k)
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  (∀ A ∈ 𝒜, φ.Realize default A.pebbles) ∧ (∀ B ∈ ℬ, ¬ φ.Realize default B.pebbles)

/-- Spoiler's one-round move on a set of boards `𝒜`: place one pebble on each board in `𝒜`. -/
@[expose] def stepSpoiler {k : ℕ} (𝒜 : Set (PebbledStructure.{u, v, w} L k))
    (move : ∀ A ∈ 𝒜, A.Carrier) : Set (PebbledStructure.{u, v, w} L (k + 1)) :=
  { A' | ∃ (A : PebbledStructure.{u, v, w} L k) (hA : A ∈ 𝒜), A' = A.addPebble (move A hA) }

@[simp] theorem mem_stepSpoiler {k : ℕ} (𝒜 : Set (PebbledStructure.{u, v, w} L k))
    (move : ∀ A ∈ 𝒜, A.Carrier) (A' : PebbledStructure.{u, v, w} L (k + 1)) :
    A' ∈ stepSpoiler 𝒜 move ↔
      ∃ (A : PebbledStructure.{u, v, w} L k) (hA : A ∈ 𝒜), A' = A.addPebble (move A hA) :=
  Iff.rfl

/-- Duplicator's oblivious one-round response on `ℬ`: make copies to place a pebble on every
element of every board in `ℬ`. -/
@[expose] def stepDuplicator {k : ℕ} (ℬ : Set (PebbledStructure.{u, v, w} L k)) :
    Set (PebbledStructure.{u, v, w} L (k + 1)) :=
  { B' | ∃ B ∈ ℬ, ∃ b : B.Carrier, B' = B.addPebble b }

@[simp] theorem mem_stepDuplicator {k : ℕ} (ℬ : Set (PebbledStructure.{u, v, w} L k))
    (B' : PebbledStructure.{u, v, w} L (k + 1)) :
    B' ∈ stepDuplicator ℬ ↔ ∃ B ∈ ℬ, ∃ b : B.Carrier, B' = B.addPebble b :=
  Iff.rfl

theorem stepSpoiler_disjoint {k : ℕ} {𝒜₁ 𝒜₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hdisj : Disjoint 𝒜₁ 𝒜₂) (m₁ : ∀ A ∈ 𝒜₁, A.Carrier) (m₂ : ∀ A ∈ 𝒜₂, A.Carrier) :
    Disjoint (stepSpoiler 𝒜₁ m₁) (stepSpoiler 𝒜₂ m₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨A₁, h₁, rfl⟩ ⟨A₂, h₂, heq⟩
  have hA : A₁ = A₂ := PebbledStructure.eq_of_addPebble_eq heq
  subst hA
  exact Set.disjoint_left.1 hdisj h₁ h₂

theorem stepDuplicator_disjoint {k : ℕ} {ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hdisj : Disjoint ℬ₁ ℬ₂) :
    Disjoint (stepDuplicator ℬ₁) (stepDuplicator ℬ₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨B₁, h₁, _, rfl⟩ ⟨B₂, h₂, _, heq⟩
  have hB : B₁ = B₂ := PebbledStructure.eq_of_addPebble_eq heq
  subst hB
  exact Set.disjoint_left.1 hdisj h₁ h₂

/-- Number of pebbles after playing pattern `P` starting from `k` pebbles (tail-recursive so
`addLen k (q :: P) = addLen (k + 1) P` definitionally). -/
@[expose] def addLen : ℕ → List Quantifier → ℕ
  | k, [] => k
  | k, _ :: P => addLen (k + 1) P

/-- Canonical embedding `Fin k → Fin (addLen k P)` preserving the initial `k` pebbles. -/
@[expose] def castAddLen : ∀ (k : ℕ) (P : List Quantifier), Fin k → Fin (addLen k P)
  | _, [], i => i
  | k, _ :: P, i => castAddLen (k + 1) P i.castSucc

/-- An explicit Spoiler strategy against Duplicator's oblivious strategy in the MS game on
`(𝒜, ℬ)` following quantifier pattern `P` (Definition 3). -/
inductive SpoilerStrategy {L : Language.{u, v}} :
    ∀ {k : ℕ}, List Quantifier → Set (PebbledStructure.{u, v, w} L k) →
      Set (PebbledStructure.{u, v, w} L k) → Type (max u v (w + 1))
  | nil {k : ℕ} (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : SpoilerStrategy [] 𝒜 ℬ
  | ex {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (move : ∀ A ∈ 𝒜, A.Carrier)
      (next : SpoilerStrategy P (stepSpoiler 𝒜 move) (stepDuplicator ℬ)) :
      SpoilerStrategy (.ex :: P) 𝒜 ℬ
  | all {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (move : ∀ B ∈ ℬ, B.Carrier)
      (next : SpoilerStrategy P (stepDuplicator 𝒜) (stepSpoiler ℬ move)) :
      SpoilerStrategy (.all :: P) 𝒜 ℬ

namespace SpoilerStrategy

/-- The set of boards remaining on the left side at the end of a Spoiler strategy. -/
def finalLeft : ∀ {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
    SpoilerStrategy P 𝒜 ℬ → Set (PebbledStructure.{u, v, w} L (addLen k P))
  | _, [], 𝒜, _, .nil _ _ => 𝒜
  | _, _ :: _, _, _, .ex _ next => next.finalLeft
  | _, _ :: _, _, _, .all _ next => next.finalLeft

/-- The set of boards remaining on the right side at the end of a Spoiler strategy. -/
def finalRight : ∀ {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
    SpoilerStrategy P 𝒜 ℬ → Set (PebbledStructure.{u, v, w} L (addLen k P))
  | _, [], _, ℬ, .nil _ _ => ℬ
  | _, _ :: _, _, _, .ex _ next => next.finalRight
  | _, _ :: _, _, _, .all _ next => next.finalRight

/-- A Spoiler strategy is winning if at the end of the game no left board and right board form
a matching pair. -/
def IsWinning {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerStrategy P 𝒜 ℬ → Prop
  | .nil 𝒜 ℬ => ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ A.IsMatchingPair B
  | .ex _ next => next.IsWinning
  | .all _ next => next.IsWinning

@[simp] theorem finalLeft_nil {k : ℕ} (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) :
    (SpoilerStrategy.nil 𝒜 ℬ).finalLeft = 𝒜 := by rw [finalLeft]

@[simp] theorem finalRight_nil {k : ℕ} (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) :
    (SpoilerStrategy.nil 𝒜 ℬ).finalRight = ℬ := by rw [finalRight]

@[simp] theorem finalLeft_ex {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ A ∈ 𝒜, A.Carrier)
    (next : SpoilerStrategy P (stepSpoiler 𝒜 move) (stepDuplicator ℬ)) :
    (SpoilerStrategy.ex move next).finalLeft = next.finalLeft := by rfl

@[simp] theorem finalRight_ex {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ A ∈ 𝒜, A.Carrier)
    (next : SpoilerStrategy P (stepSpoiler 𝒜 move) (stepDuplicator ℬ)) :
    (SpoilerStrategy.ex move next).finalRight = next.finalRight := by rfl

@[simp] theorem finalLeft_all {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ B ∈ ℬ, B.Carrier)
    (next : SpoilerStrategy P (stepDuplicator 𝒜) (stepSpoiler ℬ move)) :
    (SpoilerStrategy.all move next).finalLeft = next.finalLeft := by rfl

@[simp] theorem finalRight_all {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ B ∈ ℬ, B.Carrier)
    (next : SpoilerStrategy P (stepDuplicator 𝒜) (stepSpoiler ℬ move)) :
    (SpoilerStrategy.all move next).finalRight = next.finalRight := by rfl

@[simp] theorem isWinning_nil {k : ℕ} (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) :
    (SpoilerStrategy.nil 𝒜 ℬ).IsWinning ↔ ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ A.IsMatchingPair B := by
  rw [IsWinning]

@[simp] theorem isWinning_ex {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ A ∈ 𝒜, A.Carrier)
    (next : SpoilerStrategy P (stepSpoiler 𝒜 move) (stepDuplicator ℬ)) :
    (SpoilerStrategy.ex move next).IsWinning ↔ next.IsWinning := by rw [IsWinning]

@[simp] theorem isWinning_all {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ B ∈ ℬ, B.Carrier)
    (next : SpoilerStrategy P (stepDuplicator 𝒜) (stepSpoiler ℬ move)) :
    (SpoilerStrategy.all move next).IsWinning ↔ next.IsWinning := by rw [IsWinning]

/-- Cast a strategy along set equalities on its left and right board sets. -/
def cast {k : ℕ} {P : List Quantifier} {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (h𝒜 : 𝒜₁ = 𝒜₂) (hℬ : ℬ₁ = ℬ₂) (S : SpoilerStrategy P 𝒜₁ ℬ₁) :
    SpoilerStrategy P 𝒜₂ ℬ₂ :=
  h𝒜 ▸ hℬ ▸ S

@[simp] theorem cast_finalLeft {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (h𝒜 : 𝒜₁ = 𝒜₂) (hℬ : ℬ₁ = ℬ₂) (S : SpoilerStrategy P 𝒜₁ ℬ₁) :
    (S.cast h𝒜 hℬ).finalLeft = S.finalLeft := by
  subst h𝒜 hℬ; rfl

@[simp] theorem cast_finalRight {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (h𝒜 : 𝒜₁ = 𝒜₂) (hℬ : ℬ₁ = ℬ₂) (S : SpoilerStrategy P 𝒜₁ ℬ₁) :
    (S.cast h𝒜 hℬ).finalRight = S.finalRight := by
  subst h𝒜 hℬ; rfl

theorem isWinning_iff_final {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (S : SpoilerStrategy P 𝒜 ℬ) :
    S.IsWinning ↔ ∀ A ∈ S.finalLeft, ∀ B ∈ S.finalRight, ¬ A.IsMatchingPair B := by
  induction S with
  | nil 𝒜 ℬ => exact Iff.rfl
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih

/-- Every final left board of a strategy restricts to an initial board in `𝒜`. -/
theorem finalLeft_restrict_mem : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (S : SpoilerStrategy P 𝒜 ℬ)
    {A' : PebbledStructure.{u, v, w} L (addLen k P)},
    A' ∈ S.finalLeft → A'.restrict (castAddLen k P) ∈ 𝒜
  | _, [], _, _, .nil _ _, A', hA' => by
      rw [finalLeft] at hA'
      have : A'.restrict (castAddLen _ []) = A' := by cases A'; rfl
      rwa [this]
  | k, .ex :: P, 𝒜, ℬ, .ex move next, A', hA' => by
      rw [finalLeft] at hA'
      obtain ⟨A, hA, hAeq⟩ := finalLeft_restrict_mem next hA'
      have hres : A'.restrict (castAddLen k (.ex :: P)) =
          (A'.restrict (castAddLen (k + 1) P)).restrict Fin.castSucc := by
        cases A'; rfl
      rw [hres, hAeq, PebbledStructure.restrict_castSucc_addPebble]
      exact hA
  | k, .all :: P, 𝒜, ℬ, .all move next, A', hA' => by
      rw [finalLeft] at hA'
      obtain ⟨A, hA, a, hAeq⟩ := finalLeft_restrict_mem next hA'
      have hres : A'.restrict (castAddLen k (.all :: P)) =
          (A'.restrict (castAddLen (k + 1) P)).restrict Fin.castSucc := by
        cases A'; rfl
      rw [hres, hAeq, PebbledStructure.restrict_castSucc_addPebble]
      exact hA

/-- Every final right board of a strategy restricts to an initial board in `ℬ`. -/
theorem finalRight_restrict_mem : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (S : SpoilerStrategy P 𝒜 ℬ)
    {B' : PebbledStructure.{u, v, w} L (addLen k P)},
    B' ∈ S.finalRight → B'.restrict (castAddLen k P) ∈ ℬ
  | _, [], _, _, .nil _ _, B', hB' => by
      rw [finalRight] at hB'
      have : B'.restrict (castAddLen _ []) = B' := by cases B'; rfl
      rwa [this]
  | k, .ex :: P, 𝒜, ℬ, .ex move next, B', hB' => by
      rw [finalRight] at hB'
      obtain ⟨B, hB, b, hBeq⟩ := finalRight_restrict_mem next hB'
      have hres : B'.restrict (castAddLen k (.ex :: P)) =
          (B'.restrict (castAddLen (k + 1) P)).restrict Fin.castSucc := by
        cases B'; rfl
      rw [hres, hBeq, PebbledStructure.restrict_castSucc_addPebble]
      exact hB
  | k, .all :: P, 𝒜, ℬ, .all move next, B', hB' => by
      rw [finalRight] at hB'
      obtain ⟨B, hB, hBeq⟩ := finalRight_restrict_mem next hB'
      have hres : B'.restrict (castAddLen k (.all :: P)) =
          (B'.restrict (castAddLen (k + 1) P)).restrict Fin.castSucc := by
        cases B'; rfl
      rw [hres, hBeq, PebbledStructure.restrict_castSucc_addPebble]
      exact hB

end SpoilerStrategy

/-- Spoiler wins the MS game on `(𝒜, ℬ)` with quantifier pattern `P` (Definition 3). -/
@[expose] def SpoilerWinsPattern {k : ℕ} (P : List Quantifier)
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  ∃ S : SpoilerStrategy P 𝒜 ℬ, S.IsWinning

/-- Spoiler wins the `r`-round MS game on `(𝒜, ℬ)`. -/
def SpoilerWins {k : ℕ} (r : ℕ) (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  ∃ P : List Quantifier, P.length = r ∧ SpoilerWinsPattern P 𝒜 ℬ

/-! ### Lemma 4 and Theorem 1 (Fundamental Theorem of MS Games) -/

/-- **Lemma 4** (`paper.md:134`): Spoiler wins the `r`-round MS game on `(𝒜, ℬ)` with pattern `P`
iff there is a separating formula for `(𝒜, ℬ)` with prenex quantifier prefix `P`. -/
theorem lemma4_pattern_iff_prefix (hL : HasNoPositiveArityFunctions L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)] :
    ∀ {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      SpoilerWinsPattern P 𝒜 ℬ ↔
        ∃ φ : L.BoundedFormula Empty k, HasPrefix P φ ∧ Separates φ 𝒜 ℬ
  | k, [], 𝒜, ℬ => by
      classical
      constructor
      · rintro ⟨S, hwin⟩
        cases S with
        | nil =>
          rw [SpoilerStrategy.IsWinning] at hwin
          let types : Set (Set (PebbledStructure.ConstAtomicIndex L k)) :=
            PebbledStructure.atomicType '' 𝒜
          refine ⟨BoundedFormula.iSup fun T : types =>
              PebbledStructure.constAtomicDiagram T.1, .nil ?_, ?_, ?_⟩
          · exact PebbledStructure.isQF_iSup fun T =>
              PebbledStructure.isQF_constAtomicDiagram T.1
          · intro A hA
            rw [BoundedFormula.realize_iSup]
            exact ⟨⟨A.atomicType, A, hA, rfl⟩,
              (PebbledStructure.realize_constAtomicDiagram _ A).2 rfl⟩
          · intro B hB hreal
            rw [BoundedFormula.realize_iSup] at hreal
            obtain ⟨⟨T, A, hA, rfl⟩, hBT⟩ := hreal
            have heq := (PebbledStructure.realize_constAtomicDiagram _ B).1 hBT
            exact hwin A hA B hB (PebbledStructure.isMatchingPair_iff_atomicType_eq.2 heq.symm)
      · rintro ⟨φ, hpref, h𝒜, hℬ⟩
        cases hpref with
        | nil hqf =>
          refine ⟨.nil 𝒜 ℬ, ?_⟩
          rw [SpoilerStrategy.IsWinning]
          intro A hA B hB hmatch
          exact hℬ B hB ((hmatch.realize_iff_of_isQF hL hqf).1 (h𝒜 A hA))
  | k, .ex :: P, 𝒜, ℬ => by
      constructor
      · rintro ⟨S, hwin⟩
        cases S with
        | ex move next =>
          rw [SpoilerStrategy.IsWinning] at hwin
          obtain ⟨ψ, hpref, h𝒜', hℬ'⟩ := (lemma4_pattern_iff_prefix hL).1 ⟨next, hwin⟩
          refine ⟨ψ.ex, .ex hpref, ?_, ?_⟩
          · intro A hA
            rw [BoundedFormula.realize_ex]
            exact ⟨move A hA, h𝒜' (A.addPebble (move A hA)) ⟨A, hA, rfl⟩⟩
          · intro B hB hreal
            rw [BoundedFormula.realize_ex] at hreal
            obtain ⟨b, hb⟩ := hreal
            exact hℬ' (B.addPebble b) ⟨B, hB, b, rfl⟩ hb
      · rintro ⟨φ, hpref, h𝒜, hℬ⟩
        cases hpref with
        | ex hpref' =>
          rename_i ψ
          have hex : ∀ A ∈ 𝒜, ∃ a : A.Carrier, ψ.Realize default (A.addPebble a).pebbles := by
            intro A hA
            exact BoundedFormula.realize_ex.1 (h𝒜 A hA)
          let move : ∀ A ∈ 𝒜, A.Carrier := fun A hA => (hex A hA).choose
          have hsep : Separates ψ (stepSpoiler 𝒜 move) (stepDuplicator ℬ) := by
            refine ⟨?_, ?_⟩
            · rintro _ ⟨A, hA, rfl⟩
              exact (hex A hA).choose_spec
            · rintro _ ⟨B, hB, b, rfl⟩ hreal
              exact hℬ B hB (BoundedFormula.realize_ex.2 ⟨b, hreal⟩)
          obtain ⟨next, hwin⟩ := (lemma4_pattern_iff_prefix hL).2 ⟨ψ, hpref', hsep⟩
          exact ⟨.ex move next, hwin⟩
  | k, .all :: P, 𝒜, ℬ => by
      constructor
      · rintro ⟨S, hwin⟩
        cases S with
        | all move next =>
          rw [SpoilerStrategy.IsWinning] at hwin
          obtain ⟨ψ, hpref, h𝒜', hℬ'⟩ := (lemma4_pattern_iff_prefix hL).1 ⟨next, hwin⟩
          refine ⟨ψ.all, .all hpref, ?_, ?_⟩
          · intro A hA
            rw [BoundedFormula.realize_all]
            intro a
            exact h𝒜' (A.addPebble a) ⟨A, hA, a, rfl⟩
          · intro B hB hreal
            rw [BoundedFormula.realize_all] at hreal
            exact hℬ' (B.addPebble (move B hB)) ⟨B, hB, rfl⟩ (hreal (move B hB))
      · rintro ⟨φ, hpref, h𝒜, hℬ⟩
        cases hpref with
        | all hpref' =>
          rename_i ψ
          have hall : ∀ B ∈ ℬ, ∃ b : B.Carrier, ¬ ψ.Realize default (B.addPebble b).pebbles := by
            intro B hB
            have hnot := hℬ B hB
            rw [BoundedFormula.realize_all, not_forall] at hnot
            exact hnot
          let move : ∀ B ∈ ℬ, B.Carrier := fun B hB => (hall B hB).choose
          have hsep : Separates ψ (stepDuplicator 𝒜) (stepSpoiler ℬ move) := by
            refine ⟨?_, ?_⟩
            · rintro _ ⟨A, hA, a, rfl⟩
              exact BoundedFormula.realize_all.1 (h𝒜 A hA) a
            · rintro _ ⟨B, hB, rfl⟩
              exact (hall B hB).choose_spec
          obtain ⟨next, hwin⟩ := (lemma4_pattern_iff_prefix hL).2 ⟨ψ, hpref', hsep⟩
          exact ⟨.all move next, hwin⟩

/-! ### Basic strategy combinators: monotonicity, Observation 2, swap, sublist -/

private theorem restrict_snoc_addPebble {k k' : ℕ} (ι : Fin k → Fin k')
    (A : PebbledStructure.{u, v, w} L k') (a : A.Carrier) :
    (A.addPebble a).restrict (Fin.snoc (Fin.castSucc ∘ ι) (Fin.last k')) =
      (A.restrict ι).addPebble a := by
  cases A with
  | mk C s ne p =>
    refine congrArg (PebbledStructure.mk C s ne) (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => simp [PebbledStructure.addPebble, PebbledStructure.restrict]
    | cast j => simp [PebbledStructure.addPebble, PebbledStructure.restrict]

/-- Lift a strategy along a pebble-reindexing map `ι : Fin k → Fin k'`. -/
noncomputable def SpoilerStrategy.lift {k k' : ℕ} (ι : Fin k → Fin k') :
    ∀ {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
      (∀ A' ∈ 𝒜', A'.restrict ι ∈ 𝒜) →
      (∀ B' ∈ ℬ', B'.restrict ι ∈ ℬ) →
      SpoilerStrategy P 𝒜 ℬ → SpoilerStrategy P 𝒜' ℬ'
  | [], _, _, 𝒜', ℬ', _, _, .nil _ _ => .nil 𝒜' ℬ'
  | .ex :: _, 𝒜, ℬ, 𝒜', ℬ', h𝒜, hℬ, .ex move next =>
      let move' : ∀ A' ∈ 𝒜', A'.Carrier := fun A' hA' => move (A'.restrict ι) (h𝒜 A' hA')
      let ι' : Fin (k + 1) → Fin (k' + 1) := Fin.snoc (Fin.castSucc ∘ ι) (Fin.last k')
      have h𝒜' : ∀ X ∈ stepSpoiler 𝒜' move', X.restrict ι' ∈ stepSpoiler 𝒜 move := by
        rintro _ ⟨A', hA', rfl⟩
        exact ⟨A'.restrict ι, h𝒜 A' hA', restrict_snoc_addPebble ι A' (move' A' hA')⟩
      have hℬ' : ∀ Y ∈ stepDuplicator ℬ', Y.restrict ι' ∈ stepDuplicator ℬ := by
        rintro _ ⟨B', hB', b, rfl⟩
        exact ⟨B'.restrict ι, hℬ B' hB', b, restrict_snoc_addPebble ι B' b⟩
      .ex move' (next.lift ι' h𝒜' hℬ')
  | .all :: _, 𝒜, ℬ, 𝒜', ℬ', h𝒜, hℬ, .all move next =>
      let move' : ∀ B' ∈ ℬ', B'.Carrier := fun B' hB' => move (B'.restrict ι) (hℬ B' hB')
      let ι' : Fin (k + 1) → Fin (k' + 1) := Fin.snoc (Fin.castSucc ∘ ι) (Fin.last k')
      have h𝒜' : ∀ X ∈ stepDuplicator 𝒜', X.restrict ι' ∈ stepDuplicator 𝒜 := by
        rintro _ ⟨A', hA', a, rfl⟩
        exact ⟨A'.restrict ι, h𝒜 A' hA', a, restrict_snoc_addPebble ι A' a⟩
      have hℬ' : ∀ Y ∈ stepSpoiler ℬ' move', Y.restrict ι' ∈ stepSpoiler ℬ move := by
        rintro _ ⟨B', hB', rfl⟩
        exact ⟨B'.restrict ι, hℬ B' hB', restrict_snoc_addPebble ι B' (move' B' hB')⟩
      .all move' (next.lift ι' h𝒜' hℬ')

theorem SpoilerStrategy.lift_isWinning {k k' : ℕ} (ι : Fin k → Fin k') :
    ∀ {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')}
      (h𝒜 : ∀ A' ∈ 𝒜', A'.restrict ι ∈ 𝒜) (hℬ : ∀ B' ∈ ℬ', B'.restrict ι ∈ ℬ)
      {S : SpoilerStrategy P 𝒜 ℬ},
      S.IsWinning → (S.lift ι h𝒜 hℬ).IsWinning
  | [], _, _, _, _, h𝒜, hℬ, .nil _ _, hwin => by
      rw [lift, isWinning_nil]
      rw [isWinning_nil] at hwin
      intro A' hA' B' hB' hmatch
      exact hwin _ (h𝒜 A' hA') _ (hℬ B' hB') (hmatch.restrict ι)
  | .ex :: _, _, _, _, _, _, _, .ex _ next, hwin =>
      next.lift_isWinning _ _ _ hwin
  | .all :: _, _, _, _, _, _, _, .all _ next, hwin =>
      next.lift_isWinning _ _ _ hwin

/-- Monotonicity of `SpoilerWinsPattern` under shrinking both sides. -/
theorem SpoilerWinsPattern.mono {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ 𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k)}
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ' ⊆ ℬ) (h : SpoilerWinsPattern P 𝒜 ℬ) :
    SpoilerWinsPattern P 𝒜' ℬ' := by
  obtain ⟨S, hS⟩ := h
  have h𝒜' : ∀ A ∈ 𝒜', A.restrict id ∈ 𝒜 := fun A hA => by
    have : A.restrict id = A := by cases A; rfl
    rw [this]; exact h𝒜 hA
  have hℬ' : ∀ B ∈ ℬ', B.restrict id ∈ ℬ := fun B hB => by
    have : B.restrict id = B := by cases B; rfl
    rw [this]; exact hℬ hB
  exact ⟨S.lift id h𝒜' hℬ', S.lift_isWinning id h𝒜' hℬ' hS⟩

private theorem stepSpoiler_restrict_castSucc {k : ℕ}
    {𝒜 : Set (PebbledStructure.{u, v, w} L k)} (move : ∀ A ∈ 𝒜, A.Carrier) :
    ∀ A' ∈ stepSpoiler 𝒜 move, A'.restrict Fin.castSucc ∈ 𝒜 := by
  rintro _ ⟨A, hA, rfl⟩
  rwa [PebbledStructure.restrict_castSucc_addPebble]

private theorem stepDuplicator_restrict_castSucc {k : ℕ}
    {ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    ∀ B' ∈ stepDuplicator ℬ, B'.restrict Fin.castSucc ∈ ℬ := by
  rintro _ ⟨B, hB, b, rfl⟩
  rwa [PebbledStructure.restrict_castSucc_addPebble]

private theorem sublist_of_ne_head {q₁ q₂ : Quantifier} {P₁ P₂ : List Quantifier}
    (hne : q₁ ≠ q₂) (h : (q₁ :: P₁).Sublist (q₂ :: P₂)) : (q₁ :: P₁).Sublist P₂ := by
  cases h with
  | cons _ h' => exact h'
  | cons_cons => exact absurd rfl hne

/-- Extend a Spoiler strategy to any supersequence pattern `P₂` by inserting dummy moves. -/
noncomputable def SpoilerStrategy.extendSublist :
    ∀ {P₂ : List Quantifier} {k : ℕ} {P₁ : List Quantifier}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      P₁.Sublist P₂ → SpoilerStrategy P₁ 𝒜 ℬ → SpoilerStrategy P₂ 𝒜 ℬ
  | [], _, [], 𝒜, ℬ, _, .nil _ _ => .nil 𝒜 ℬ
  | [], _, _ :: _, _, _, hsub, _ => nomatch hsub
  | .ex :: P₂, _, [], 𝒜, ℬ, _, S =>
      let move : ∀ A ∈ 𝒜, A.Carrier := fun A _ => Classical.arbitrary A.Carrier
      .ex move ((S.lift Fin.castSucc (stepSpoiler_restrict_castSucc move)
        stepDuplicator_restrict_castSucc).extendSublist (List.nil_sublist P₂))
  | .all :: P₂, _, [], 𝒜, ℬ, _, S =>
      let move : ∀ B ∈ ℬ, B.Carrier := fun B _ => Classical.arbitrary B.Carrier
      .all move ((S.lift Fin.castSucc stepDuplicator_restrict_castSucc
        (stepSpoiler_restrict_castSucc move)).extendSublist (List.nil_sublist P₂))
  | .ex :: _, _, .ex :: _, _, _, hsub, .ex move next =>
      .ex move (next.extendSublist (List.cons_sublist_cons.1 hsub))
  | .ex :: _, _, .all :: _, 𝒜, ℬ, hsub, S =>
      let move : ∀ A ∈ 𝒜, A.Carrier := fun A _ => Classical.arbitrary A.Carrier
      .ex move ((S.lift Fin.castSucc (stepSpoiler_restrict_castSucc move)
        stepDuplicator_restrict_castSucc).extendSublist (sublist_of_ne_head (by decide) hsub))
  | .all :: _, _, .all :: _, _, _, hsub, .all move next =>
      .all move (next.extendSublist (List.cons_sublist_cons.1 hsub))
  | .all :: _, _, .ex :: _, 𝒜, ℬ, hsub, S =>
      let move : ∀ B ∈ ℬ, B.Carrier := fun B _ => Classical.arbitrary B.Carrier
      .all move ((S.lift Fin.castSucc stepDuplicator_restrict_castSucc
        (stepSpoiler_restrict_castSucc move)).extendSublist (sublist_of_ne_head (by decide) hsub))

theorem SpoilerStrategy.extendSublist_isWinning :
    ∀ {P₂ : List Quantifier} {k : ℕ} {P₁ : List Quantifier}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (hsub : P₁.Sublist P₂) {S : SpoilerStrategy P₁ 𝒜 ℬ},
      S.IsWinning → (S.extendSublist hsub).IsWinning
  | [], _, [], _, _, _, .nil _ _, hwin => by rw [extendSublist]; exact hwin
  | [], _, _ :: _, _, _, hsub, _, _ => nomatch hsub
  | .ex :: _, _, [], _, _, _, S, hwin => by
      rw [extendSublist, isWinning_ex]
      exact extendSublist_isWinning _ (S.lift_isWinning _ _ _ hwin)
  | .all :: _, _, [], _, _, _, S, hwin => by
      rw [extendSublist, isWinning_all]
      exact extendSublist_isWinning _ (S.lift_isWinning _ _ _ hwin)
  | .ex :: _, _, .ex :: _, _, _, hsub, .ex _ next, hwin => by
      rw [extendSublist, isWinning_ex]
      exact extendSublist_isWinning (List.cons_sublist_cons.1 hsub) hwin
  | .ex :: _, _, .all :: _, _, _, _, S, hwin => by
      rw [extendSublist, isWinning_ex]
      exact extendSublist_isWinning _ (S.lift_isWinning _ _ _ hwin)
  | .all :: _, _, .all :: _, _, _, hsub, .all _ next, hwin => by
      rw [extendSublist, isWinning_all]
      exact extendSublist_isWinning (List.cons_sublist_cons.1 hsub) hwin
  | .all :: _, _, .ex :: _, _, _, _, S, hwin => by
      rw [extendSublist, isWinning_all]
      exact extendSublist_isWinning _ (S.lift_isWinning _ _ _ hwin)

/-- If Spoiler wins with pattern `P₁` and `P₁` is a sublist of `P₂`, then Spoiler wins with
pattern `P₂`. -/
theorem SpoilerWinsPattern.of_sublist {k : ℕ} {P₁ P₂ : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hsub : P₁.Sublist P₂) (h : SpoilerWinsPattern P₁ 𝒜 ℬ) :
    SpoilerWinsPattern P₂ 𝒜 ℬ := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S.extendSublist hsub, S.extendSublist_isWinning hsub hS⟩

/-- **Theorem 1 (Fundamental Theorem of MS Games)** (`paper.md:94`): Spoiler has a winning
strategy in the `r`-round MS game on `(𝒜, ℬ)` iff there is a formula with at most `r` quantifiers
separating `𝒜` and `ℬ`. -/
theorem theorem1_fundamental_ms (hL : HasNoPositiveArityFunctions L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)]
    {k r : ℕ} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerWins r 𝒜 ℬ ↔
      ∃ φ : L.BoundedFormula Empty k, quantifierNumber φ ≤ r ∧ Separates φ 𝒜 ℬ := by
  constructor
  · rintro ⟨P, rfl, hwin⟩
    obtain ⟨φ, hpref, hsep⟩ := (lemma4_pattern_iff_prefix hL).1 hwin
    exact ⟨φ, hpref.quantifierNumber.le, hsep⟩
  · rintro ⟨φ, hqn, hsep⟩
    obtain ⟨P, ψ, hPlen, hpref, hequiv⟩ := exists_prenex_hasPrefix_equiv φ
    have hsepψ : Separates ψ 𝒜 ℬ :=
      ⟨fun A hA => (hequiv A.Carrier default A.pebbles).2 (hsep.1 A hA),
       fun B hB hreal => hsep.2 B hB ((hequiv B.Carrier default B.pebbles).1 hreal)⟩
    have hwinP : SpoilerWinsPattern P 𝒜 ℬ :=
      (lemma4_pattern_iff_prefix hL).2 ⟨ψ, hpref, hsepψ⟩
    let P' : List Quantifier := P ++ List.replicate (r - P.length) .all
    refine ⟨P', ?_, hwinP.of_sublist (List.sublist_append_left P _)⟩
    simp only [P', List.length_append, List.length_replicate]
    omega

/-- Swapping left and right sides flips every quantifier in a winning strategy. -/
def SpoilerStrategy.swap : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
    SpoilerStrategy P 𝒜 ℬ → SpoilerStrategy (flipPat P) ℬ 𝒜
  | _, [], 𝒜, ℬ, .nil _ _ => .nil ℬ 𝒜
  | _, .ex :: _, _, _, .ex move next => .all move next.swap
  | _, .all :: _, _, _, .all move next => .ex move next.swap

theorem SpoilerStrategy.swap_isWinning : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} {S : SpoilerStrategy P 𝒜 ℬ},
    S.IsWinning → S.swap.IsWinning
  | _, [], _, _, .nil _ _, hwin => by
      rw [isWinning_nil] at hwin
      intro B hB A hA hmatch
      exact hwin A hA B hB hmatch.symm
  | _, .ex :: _, _, _, .ex _ next, hwin =>
      next.swap_isWinning hwin
  | _, .all :: _, _, _, .all _ next, hwin =>
      next.swap_isWinning hwin

theorem SpoilerWinsPattern.swap {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (h : SpoilerWinsPattern P 𝒜 ℬ) : SpoilerWinsPattern (flipPat P) ℬ 𝒜 := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S.swap, S.swap_isWinning hS⟩

/-- A trivial dummy strategy when no board in `𝒜` matches any board in `ℬ`. -/
noncomputable def SpoilerStrategy.dummy :
    ∀ {k : ℕ} (P : List Quantifier) (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)),
      SpoilerStrategy P 𝒜 ℬ
  | _, [], 𝒜, ℬ => .nil 𝒜 ℬ
  | _, .ex :: P, _, _ =>
      .ex (fun A _ => Classical.arbitrary A.Carrier) (dummy P _ _)
  | _, .all :: P, _, _ =>
      .all (fun B _ => Classical.arbitrary B.Carrier) (dummy P _ _)

theorem SpoilerStrategy.dummy_isWinning :
    ∀ {k : ℕ} (P : List Quantifier) {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      (∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ A.IsMatchingPair B) → (dummy P 𝒜 ℬ).IsWinning
  | _, [], _, _, h => by rw [dummy, isWinning_nil]; exact h
  | _, .ex :: P, _, _, h => by
      rw [dummy, isWinning_ex]
      exact dummy_isWinning P fun _ ⟨A, hA, hAeq⟩ _ ⟨B, hB, b, hBeq⟩ hmatch => by
        subst hAeq hBeq
        exact h A hA B hB hmatch.of_addPebble
  | _, .all :: P, _, _, h => by
      rw [dummy, isWinning_all]
      exact dummy_isWinning P fun _ ⟨A, hA, a, hAeq⟩ _ ⟨B, hB, hBeq⟩ hmatch => by
        subst hAeq hBeq
        exact h A hA B hB hmatch.of_addPebble

theorem SpoilerWinsPattern.of_no_matching {k : ℕ} (P : List Quantifier)
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ A.IsMatchingPair B) : SpoilerWinsPattern P 𝒜 ℬ :=
  ⟨SpoilerStrategy.dummy P 𝒜 ℬ, SpoilerStrategy.dummy_isWinning P h⟩

/-! ### Lemma 5 (Parallel Play) and Lemma 6 (Generalized Parallel Play) -/

private theorem stepSpoiler_union_eq {k : ℕ}
    {𝒜₁ 𝒜₂ : Set (PebbledStructure.{u, v, w} L k)} (hA : Disjoint 𝒜₁ 𝒜₂)
    (m₁ : ∀ A ∈ 𝒜₁, A.Carrier) (m₂ : ∀ A ∈ 𝒜₂, A.Carrier) :
    let _ := Classical.propDecidable
    stepSpoiler (𝒜₁ ∪ 𝒜₂) (fun A h =>
      if h₁ : A ∈ 𝒜₁ then m₁ A h₁ else m₂ A (h.resolve_left h₁)) =
    stepSpoiler 𝒜₁ m₁ ∪ stepSpoiler 𝒜₂ m₂ := by
  classical
  ext X
  constructor
  · rintro ⟨A, hmem, rfl⟩
    by_cases h₁ : A ∈ 𝒜₁
    · left; exact ⟨A, h₁, by simp [h₁]⟩
    · right; exact ⟨A, hmem.resolve_left h₁, by simp [h₁]⟩
  · rintro (⟨A, h₁, rfl⟩ | ⟨A, h₂, rfl⟩)
    · exact ⟨A, Or.inl h₁, by simp [h₁]⟩
    · have h₁ : A ∉ 𝒜₁ := fun h => Set.disjoint_left.1 hA h h₂
      exact ⟨A, Or.inr h₂, by simp [h₁]⟩

private theorem stepDuplicator_union_eq {k : ℕ}
    (ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)) :
    stepDuplicator (ℬ₁ ∪ ℬ₂) = stepDuplicator ℬ₁ ∪ stepDuplicator ℬ₂ := by
  ext Y
  simp only [stepDuplicator, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, h₁ | h₂, b, rfl⟩
    · exact Or.inl ⟨B, h₁, b, rfl⟩
    · exact Or.inr ⟨B, h₂, b, rfl⟩
  · rintro (⟨B, h₁, b, rfl⟩ | ⟨B, h₂, b, rfl⟩)
    · exact ⟨B, Or.inl h₁, b, rfl⟩
    · exact ⟨B, Or.inr h₂, b, rfl⟩

/-- Combine two Spoiler strategies of the same pattern on disjoint partitions in parallel. -/
noncomputable def SpoilerStrategy.parallelTwo :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)},
      Disjoint 𝒜₁ 𝒜₂ → Disjoint ℬ₁ ℬ₂ →
      SpoilerStrategy P 𝒜₁ ℬ₁ → SpoilerStrategy P 𝒜₂ ℬ₂ →
      SpoilerStrategy P (𝒜₁ ∪ 𝒜₂) (ℬ₁ ∪ ℬ₂)
  | _, [], 𝒜₁, 𝒜₂, ℬ₁, ℬ₂, _, _, .nil _ _, .nil _ _ => .nil (𝒜₁ ∪ 𝒜₂) (ℬ₁ ∪ ℬ₂)
  | _, .ex :: _, 𝒜₁, _, ℬ₁, ℬ₂, hA, hB, .ex m₁ next₁, .ex m₂ next₂ =>
      let _ := Classical.propDecidable
      .ex (fun A h => if h₁ : A ∈ 𝒜₁ then m₁ A h₁ else m₂ A (h.resolve_left h₁))
        ((next₁.parallelTwo (stepSpoiler_disjoint hA m₁ m₂) (stepDuplicator_disjoint hB) next₂).cast
          (stepSpoiler_union_eq hA m₁ m₂).symm (stepDuplicator_union_eq ℬ₁ ℬ₂).symm)
  | _, .all :: _, 𝒜₁, 𝒜₂, ℬ₁, _, hA, hB, .all m₁ next₁, .all m₂ next₂ =>
      let _ := Classical.propDecidable
      .all (fun B h => if h₁ : B ∈ ℬ₁ then m₁ B h₁ else m₂ B (h.resolve_left h₁))
        ((next₁.parallelTwo (stepDuplicator_disjoint hA) (stepSpoiler_disjoint hB m₁ m₂) next₂).cast
          (stepDuplicator_union_eq 𝒜₁ 𝒜₂).symm (stepSpoiler_union_eq hB m₁ m₂).symm)

private theorem parallelTwo_final :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
      (hA : Disjoint 𝒜₁ 𝒜₂) (hB : Disjoint ℬ₁ ℬ₂)
      (S₁ : SpoilerStrategy P 𝒜₁ ℬ₁) (S₂ : SpoilerStrategy P 𝒜₂ ℬ₂),
      (S₁.parallelTwo hA hB S₂).finalLeft = S₁.finalLeft ∪ S₂.finalLeft ∧
      (S₁.parallelTwo hA hB S₂).finalRight = S₁.finalRight ∪ S₂.finalRight
  | _, [], _, _, _, _, _, _, .nil _ _, .nil _ _ => ⟨rfl, rfl⟩
  | _, .ex :: _, _, _, _, _, hA, hB, .ex m₁ next₁, .ex m₂ next₂ => by
      have ih := parallelTwo_final (stepSpoiler_disjoint hA m₁ m₂) (stepDuplicator_disjoint hB)
        next₁ next₂
      simp only [SpoilerStrategy.parallelTwo, SpoilerStrategy.finalLeft_ex,
        SpoilerStrategy.finalRight_ex, SpoilerStrategy.cast_finalLeft,
        SpoilerStrategy.cast_finalRight]
      exact ih
  | _, .all :: _, _, _, _, _, hA, hB, .all m₁ next₁, .all m₂ next₂ => by
      have ih := parallelTwo_final (stepDuplicator_disjoint hA) (stepSpoiler_disjoint hB m₁ m₂)
        next₁ next₂
      simp only [SpoilerStrategy.parallelTwo, SpoilerStrategy.finalLeft_all,
        SpoilerStrategy.finalRight_all, SpoilerStrategy.cast_finalLeft,
        SpoilerStrategy.cast_finalRight]
      exact ih

/-- **Lemma 5 (Parallel Play Lemma)** (`paper.md:141`): If `(𝒜, ℬ)` is partitioned into
`(𝒜₁ ⊔ 𝒜₂, ℬ₁ ⊔ ℬ₂)` with winning strategies `S₁, S₂` of the same pattern `P` and no
cross-matching pairs at the end of the sub-games, then Spoiler wins `(𝒜, ℬ)` with pattern `P`. -/
theorem lemma5_parallel_play {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hA : Disjoint 𝒜₁ 𝒜₂) (hB : Disjoint ℬ₁ ℬ₂)
    (S₁ : SpoilerStrategy P 𝒜₁ ℬ₁) (S₂ : SpoilerStrategy P 𝒜₂ ℬ₂)
    (hwin₁ : S₁.IsWinning) (hwin₂ : S₂.IsWinning)
    (hcross₁₂ : ∀ A ∈ S₁.finalLeft, ∀ B ∈ S₂.finalRight, ¬ A.IsMatchingPair B)
    (hcross₂₁ : ∀ A ∈ S₂.finalLeft, ∀ B ∈ S₁.finalRight, ¬ A.IsMatchingPair B) :
    SpoilerWinsPattern P (𝒜₁ ∪ 𝒜₂) (ℬ₁ ∪ ℬ₂) := by
  refine ⟨S₁.parallelTwo hA hB S₂, (SpoilerStrategy.isWinning_iff_final _).2 ?_⟩
  rcases parallelTwo_final hA hB S₁ S₂ with ⟨hFL, hFR⟩
  rw [hFL, hFR]
  rintro A (hA₁ | hA₂) B (hB₁ | hB₂)
  · exact (SpoilerStrategy.isWinning_iff_final S₁).1 hwin₁ A hA₁ B hB₁
  · exact hcross₁₂ A hA₁ B hB₂
  · exact hcross₂₁ A hA₂ B hB₁
  · exact (SpoilerStrategy.isWinning_iff_final S₂).1 hwin₂ A hA₂ B hB₂

private def exHeadMove {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerStrategy (.ex :: P) 𝒜 ℬ → (∀ A ∈ 𝒜, A.Carrier)
  | .ex m _ => m

private def exTail {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    (S : SpoilerStrategy (.ex :: P) 𝒜 ℬ) →
      SpoilerStrategy P (stepSpoiler 𝒜 (exHeadMove S)) (stepDuplicator ℬ)
  | .ex _ next => next

private theorem exTail_final {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (S : SpoilerStrategy (.ex :: P) 𝒜 ℬ) :
    (exTail S).finalLeft = S.finalLeft ∧ (exTail S).finalRight = S.finalRight := by
  cases S with
  | ex _ next => exact ⟨rfl, rfl⟩

private def allHeadMove {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerStrategy (.all :: P) 𝒜 ℬ → (∀ B ∈ ℬ, B.Carrier)
  | .all m _ => m

private def allTail {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    (S : SpoilerStrategy (.all :: P) 𝒜 ℬ) →
      SpoilerStrategy P (stepDuplicator 𝒜) (stepSpoiler ℬ (allHeadMove S))
  | .all _ next => next

private theorem allTail_final {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (S : SpoilerStrategy (.all :: P) 𝒜 ℬ) :
    (allTail S).finalLeft = S.finalLeft ∧ (allTail S).finalRight = S.finalRight := by
  cases S with
  | all _ next => exact ⟨rfl, rfl⟩

private theorem stepSpoiler_iUnion_eq {ι : Type*} {k : ℕ}
    {𝒜 : ι → Set (PebbledStructure.{u, v, w} L k)}
    (hA : Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)))
    (m_i : ∀ i, ∀ A ∈ 𝒜 i, A.Carrier) :
    stepSpoiler (⋃ i, 𝒜 i)
      (fun A hmem => m_i (Set.mem_iUnion.1 hmem).choose A (Set.mem_iUnion.1 hmem).choose_spec) =
    ⋃ i, stepSpoiler (𝒜 i) (m_i i) := by
  have hm_eq : ∀ i A (hAi : A ∈ 𝒜 i) (hmem : A ∈ ⋃ j, 𝒜 j),
      m_i (Set.mem_iUnion.1 hmem).choose A (Set.mem_iUnion.1 hmem).choose_spec = m_i i A hAi := by
    intro i A hAi hmem
    have huniq : (Set.mem_iUnion.1 hmem).choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hA hne) (Set.mem_iUnion.1 hmem).choose_spec hAi
    have hsubst : ∀ (j : ι) (hj : A ∈ 𝒜 j), j = i → m_i j A hj = m_i i A hAi := by
      rintro _ _ rfl; rfl
    exact hsubst _ _ huniq
  ext X
  constructor
  · rintro ⟨A, hmem, rfl⟩
    obtain ⟨i, hAi⟩ := Set.mem_iUnion.1 hmem
    exact Set.mem_iUnion.2 ⟨i, A, hAi, by dsimp only; rw [hm_eq i A hAi hmem]⟩
  · intro hX
    obtain ⟨i, A, hAi, rfl⟩ := Set.mem_iUnion.1 hX
    have hmem : A ∈ ⋃ j, 𝒜 j := Set.mem_iUnion.2 ⟨i, hAi⟩
    exact ⟨A, hmem, by dsimp only; rw [hm_eq i A hAi hmem]⟩

private theorem stepDuplicator_iUnion_eq {ι : Type*} {k : ℕ}
    (ℬ : ι → Set (PebbledStructure.{u, v, w} L k)) :
    stepDuplicator (⋃ i, ℬ i) = ⋃ i, stepDuplicator (ℬ i) := by
  ext Y
  simp only [stepDuplicator, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, ⟨i, hBi⟩, b, rfl⟩
    exact ⟨i, B, hBi, b, rfl⟩
  · rintro ⟨i, B, hBi, b, rfl⟩
    exact ⟨B, ⟨i, hBi⟩, b, rfl⟩

/-- Combine an indexed family of Spoiler strategies of the same pattern on pairwise disjoint
partitions in parallel. -/
noncomputable def SpoilerStrategy.parallelFamily {ι : Type*} :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)},
      Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)) →
      Pairwise (fun i j => Disjoint (ℬ i) (ℬ j)) →
      (∀ i, SpoilerStrategy P (𝒜 i) (ℬ i)) →
      SpoilerStrategy P (⋃ i, 𝒜 i) (⋃ i, ℬ i)
  | _, [], 𝒜, ℬ, _, _, _ => .nil (⋃ i, 𝒜 i) (⋃ i, ℬ i)
  | _, .ex :: _, _, ℬ, hA, hB, S =>
      let m_i := fun i => exHeadMove (S i)
      .ex (fun A hmem =>
          m_i (Set.mem_iUnion.1 hmem).choose A (Set.mem_iUnion.1 hmem).choose_spec)
        ((SpoilerStrategy.parallelFamily
            (fun _ _ hij => stepSpoiler_disjoint (hA hij) (m_i _) (m_i _))
            (fun _ _ hij => stepDuplicator_disjoint (hB hij))
            (fun i => exTail (S i))).cast
          (stepSpoiler_iUnion_eq hA m_i).symm (stepDuplicator_iUnion_eq ℬ).symm)
  | _, .all :: _, 𝒜, _, hA, hB, S =>
      let m_i := fun i => allHeadMove (S i)
      .all (fun B hmem =>
          m_i (Set.mem_iUnion.1 hmem).choose B (Set.mem_iUnion.1 hmem).choose_spec)
        ((SpoilerStrategy.parallelFamily
            (fun _ _ hij => stepDuplicator_disjoint (hA hij))
            (fun _ _ hij => stepSpoiler_disjoint (hB hij) (m_i _) (m_i _))
            (fun i => allTail (S i))).cast
          (stepDuplicator_iUnion_eq 𝒜).symm (stepSpoiler_iUnion_eq hB m_i).symm)

private theorem parallelFamily_final {ι : Type*} :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
      (hA : Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)))
      (hB : Pairwise (fun i j => Disjoint (ℬ i) (ℬ j)))
      (S : ∀ i, SpoilerStrategy P (𝒜 i) (ℬ i)),
      (SpoilerStrategy.parallelFamily hA hB S).finalLeft = ⋃ i, (S i).finalLeft ∧
      (SpoilerStrategy.parallelFamily hA hB S).finalRight = ⋃ i, (S i).finalRight
  | _, [], _, _, _, _, S => by
      constructor
      · rw [SpoilerStrategy.parallelFamily, SpoilerStrategy.finalLeft_nil]
        exact Set.iUnion_congr fun i => by cases S i; rw [SpoilerStrategy.finalLeft_nil]
      · rw [SpoilerStrategy.parallelFamily, SpoilerStrategy.finalRight_nil]
        exact Set.iUnion_congr fun i => by cases S i; rw [SpoilerStrategy.finalRight_nil]
  | _, .ex :: _, _, _, hA, hB, S => by
      have ih := parallelFamily_final
        (fun _ _ hij => stepSpoiler_disjoint (hA hij) (exHeadMove (S _)) (exHeadMove (S _)))
        (fun _ _ hij => stepDuplicator_disjoint (hB hij))
        (fun i => exTail (S i))
      simp only [SpoilerStrategy.parallelFamily, SpoilerStrategy.finalLeft_ex,
        SpoilerStrategy.finalRight_ex, SpoilerStrategy.cast_finalLeft,
        SpoilerStrategy.cast_finalRight]
      constructor
      · rw [ih.1]
        exact Set.iUnion_congr fun i => (exTail_final (S i)).1
      · rw [ih.2]
        exact Set.iUnion_congr fun i => (exTail_final (S i)).2
  | _, .all :: _, _, _, hA, hB, S => by
      have ih := parallelFamily_final
        (fun _ _ hij => stepDuplicator_disjoint (hA hij))
        (fun _ _ hij => stepSpoiler_disjoint (hB hij) (allHeadMove (S _)) (allHeadMove (S _)))
        (fun i => allTail (S i))
      simp only [SpoilerStrategy.parallelFamily, SpoilerStrategy.finalLeft_all,
        SpoilerStrategy.finalRight_all, SpoilerStrategy.cast_finalLeft,
        SpoilerStrategy.cast_finalRight]
      constructor
      · rw [ih.1]
        exact Set.iUnion_congr fun i => (allTail_final (S i)).1
      · rw [ih.2]
        exact Set.iUnion_congr fun i => (allTail_final (S i)).2

/-- **Lemma 6 (Generalized Parallel Play Lemma)** (`paper.md:158`): If `(𝒜, ℬ)` is partitioned
into `(⨆ i, 𝒜 i, ⨆ i, ℬ i)`, each sub-game `(𝒜 i, ℬ i)` has a winning strategy `S i` whose
pattern `P_i` is a sublist of `P`, and the extended strategies have no cross-matching pairs at
the end, then Spoiler wins `(⨆ i, 𝒜 i, ⨆ i, ℬ i)` with pattern `P`. -/
theorem lemma6_generalized_parallel_play {ι : Type*} {k : ℕ} {P : List Quantifier}
    {P_i : ι → List Quantifier}
    {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
    (hA : Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)))
    (hB : Pairwise (fun i j => Disjoint (ℬ i) (ℬ j)))
    (hsub : ∀ i, (P_i i).Sublist P)
    (S : ∀ i, SpoilerStrategy (P_i i) (𝒜 i) (ℬ i))
    (hwin : ∀ i, (S i).IsWinning)
    (hcross : ∀ i j, i ≠ j →
      ∀ A ∈ ((S i).extendSublist (hsub i)).finalLeft,
      ∀ B ∈ ((S j).extendSublist (hsub j)).finalRight,
      ¬ A.IsMatchingPair B) :
    SpoilerWinsPattern P (⋃ i, 𝒜 i) (⋃ i, ℬ i) := by
  let S' : ∀ i, SpoilerStrategy P (𝒜 i) (ℬ i) := fun i => (S i).extendSublist (hsub i)
  refine ⟨SpoilerStrategy.parallelFamily hA hB S', (SpoilerStrategy.isWinning_iff_final _).2 ?_⟩
  rcases parallelFamily_final hA hB S' with ⟨hFL, hFR⟩
  rw [hFL, hFR]
  intro A hAmem B hBmem
  obtain ⟨i, hAi⟩ := Set.mem_iUnion.1 hAmem
  obtain ⟨j, hBj⟩ := Set.mem_iUnion.1 hBmem
  by_cases hij : i = j
  · subst hij
    exact (SpoilerStrategy.isWinning_iff_final (S' i)).1
      ((S i).extendSublist_isWinning (hsub i) (hwin i)) A hAi B hBj
  · exact hcross i j hij A hAi B hBj

/-- Corollary of Lemma 6 when distinct parts `𝒜 i` and `ℬ j` (`i ≠ j`) already have no matching
pairs before the sub-games start. -/
theorem generalized_parallel_play_of_disjoint_classes {ι : Type*} {k : ℕ} {P : List Quantifier}
    {P_i : ι → List Quantifier}
    {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
    (hA : Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)))
    (hB : Pairwise (fun i j => Disjoint (ℬ i) (ℬ j)))
    (hsub : ∀ i, (P_i i).Sublist P)
    (hwin : ∀ i, SpoilerWinsPattern (P_i i) (𝒜 i) (ℬ i))
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒜 i, ∀ B ∈ ℬ j, ¬ A.IsMatchingPair B) :
    SpoilerWinsPattern P (⋃ i, 𝒜 i) (⋃ i, ℬ i) := by
  choose S hS using hwin
  refine lemma6_generalized_parallel_play hA hB hsub S hS ?_
  intro i j hij A' hA' B' hB' hmatch
  have hAi := SpoilerStrategy.finalLeft_restrict_mem _ hA'
  have hBj := SpoilerStrategy.finalRight_restrict_mem _ hB'
  exact hcross i j hij _ hAi _ hBj (hmatch.restrict (castAddLen k P))

/-! ### Observation 2: Discarding unmatched boards -/

/-- **Observation 2** (`paper.md:102`, left side): Discarding boards on the left that match no
board on the right does not affect Spoiler winning with pattern `P`. -/
theorem observation2_discard_left {k : ℕ} {P : List Quantifier}
    {𝒜 𝒜' ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hsub : 𝒜' ⊆ 𝒜)
    (hunmatched : ∀ A ∈ 𝒜 \ 𝒜', ∀ B ∈ ℬ, ¬ A.IsMatchingPair B) :
    SpoilerWinsPattern P 𝒜 ℬ ↔ SpoilerWinsPattern P 𝒜' ℬ := by
  constructor
  · exact fun h => h.mono hsub Set.Subset.rfl
  · intro h
    obtain ⟨S, hS⟩ := h
    have hA : Disjoint 𝒜' (𝒜 \ 𝒜') := Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁
    have hB : Disjoint ℬ (∅ : Set (PebbledStructure L k)) := Set.disjoint_empty _
    have hU : 𝒜' ∪ (𝒜 \ 𝒜') = 𝒜 := Set.union_sdiff_cancel hsub
    have hBU : ℬ ∪ ∅ = ℬ := Set.union_empty ℬ
    rw [← hU, ← hBU]
    refine lemma5_parallel_play hA hB S (SpoilerStrategy.dummy P (𝒜 \ 𝒜') ∅) hS
      (SpoilerStrategy.dummy_isWinning P fun _ _ _ h => h.elim)
      (fun _ _ _ h => by
        have := SpoilerStrategy.finalRight_restrict_mem _ h
        exact this.elim)
      (fun A' hA' B' hB' hmatch => ?_)
    have hAdiff := SpoilerStrategy.finalLeft_restrict_mem _ hA'
    have hBmem := SpoilerStrategy.finalRight_restrict_mem _ hB'
    exact hunmatched _ hAdiff _ hBmem (hmatch.restrict (castAddLen k P))

/-- **Observation 2** (`paper.md:102`, right side): Discarding boards on the right that match no
board on the left does not affect Spoiler winning with pattern `P`. -/
theorem observation2_discard_right {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ ℬ' : Set (PebbledStructure.{u, v, w} L k)}
    (hsub : ℬ' ⊆ ℬ)
    (hunmatched : ∀ A ∈ 𝒜, ∀ B ∈ ℬ \ ℬ', ¬ A.IsMatchingPair B) :
    SpoilerWinsPattern P 𝒜 ℬ ↔ SpoilerWinsPattern P 𝒜 ℬ' := by
  constructor
  · exact fun h => h.mono Set.Subset.rfl hsub
  · intro h
    have h' := h.swap
    have hres := (observation2_discard_left hsub fun B hB A hA hm =>
      hunmatched A hA B hB hm.symm).2 h'
    simpa only [flipPat_flipPat] using hres.swap

/-- Existential step rule for `SpoilerWinsPattern`. -/
theorem spoilerWinsPattern_ex_cons {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ A ∈ 𝒜, A.Carrier)
    (hnext : SpoilerWinsPattern P (stepSpoiler 𝒜 move) (stepDuplicator ℬ)) :
    SpoilerWinsPattern (.ex :: P) 𝒜 ℬ := by
  obtain ⟨S, hS⟩ := hnext
  exact ⟨.ex move S, hS⟩

/-- Universal step rule for `SpoilerWinsPattern`. -/
theorem spoilerWinsPattern_all_cons {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ B ∈ ℬ, B.Carrier)
    (hnext : SpoilerWinsPattern P (stepDuplicator 𝒜) (stepSpoiler ℬ move)) :
    SpoilerWinsPattern (.all :: P) 𝒜 ℬ := by
  obtain ⟨S, hS⟩ := hnext
  exact ⟨.all move S, hS⟩

end Papers.lipics_mfcs_2024_34
