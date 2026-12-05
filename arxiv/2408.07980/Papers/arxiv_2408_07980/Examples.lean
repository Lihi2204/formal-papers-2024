module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Van Laer, Simon Vandevelde, Joost
   Vennekens, "Efficiently grounding FOL using bit vectors", arXiv:2408.07980,
   https://arxiv.org/abs/2408.07980. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07980.Grounding

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Worked Examples and Multi-Sorted Non-Vacuity Witnesses

Formalizes all three worked examples and the Section 4 bit matrix calculations of Van Laer,
Vandevelde, and Vennekens, "Efficiently grounding FOL using bit vectors" (`arXiv:2408.07980`),
together with a genuinely multi-sorted non-degenerate joint non-vacuity witness.

## Main results

- `Papers.arxiv_2408_07980.ex1_satSet_P`, `ex1_satSet_notQ`, `ex1_satSet_F`:
  Example 1 (`main.tex:213-227`), computing $[P(x, y) \land \neg Q(x, y) :: (x, y)]_S = \{(b, a)\}$.
- `Papers.arxiv_2408_07980.ex2_bv_porq`, `ex2_bv_q_xy`, `ex2_bv_q_yx`,
  `ex2_bv_py_and_qx`, `ex2_bv_forall_elim`:
  Example 2 (`main.tex:393-403`) and all Section 4 bit vector matrix calculations
  (`main.tex:405-564`, `main.tex:638-665`).
- `Papers.arxiv_2408_07980.ex3_isGroundingFor`:
  Example 3 (`main.tex:686-695`), splitting and grounding $\forall x : P(x) \lor Q(x)$ to
  $\bigwedge_{d \in [\neg P(x) :: (x)]_{S_0}} Q(d)$.
- `Papers.arxiv_2408_07980.multiType_joint_nonvacuity`:
  non-degenerate two-type finite structure ($|T_0| = 2, |T_1| = 3, |D| = 5$) jointly inhabiting
  `IsTypedStructure` and all main grounding and bit-vector hypotheses.
-/

public section

namespace Papers.arxiv_2408_07980

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### Example 1 (`main.tex:213-227`) -/

section Example1

/-- Domain $\{a, b\}$ of Example 1 (`main.tex:215`). -/
inductive Ex1Dom : Type
  | a
  | b
  deriving DecidableEq

/-- `Fintype` instance for `Ex1Dom`. -/
local instance instFintypeEx1Dom : Fintype Ex1Dom where
  elems := {Ex1Dom.a, Ex1Dom.b}
  complete x := by cases x <;> simp

/-- Binary relation symbols $P/2$ and $Q/2$ of Example 1 (`main.tex:214`). -/
inductive Ex1Rel2 : Type
  | p
  | q
  deriving DecidableEq

/-- Vocabulary of Example 1: one unary type `T` and two binary predicates `P/2`, `Q/2`
(`main.tex:214`). -/
@[expose]
def ex1Lang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | 2 => Ex1Rel2
    | _ => Empty

/-- Type signature of Example 1 with single type `T`. -/
def ex1TypeSig : TypeSignature ex1Lang Unit where
  typePred _ := ()

/-- Predicate symbol $P/2$ in Example 1. -/
def ex1P : ex1Lang.Relations 2 := Ex1Rel2.p

/-- Predicate symbol $Q/2$ in Example 1. -/
def ex1Q : ex1Lang.Relations 2 := Ex1Rel2.q

/-- Structure $S$ of Example 1: $T^S = \{a, b\}$, $P^S = \{(a, a), (b, a)\}$,
$Q^S = \{(a, b), (a, a)\}$ (`main.tex:215`). -/
local instance instEx1Structure : ex1Lang.Structure Ex1Dom where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, () => True
    | 2, Ex1Rel2.p => (xs 0 = Ex1Dom.a ∧ xs 1 = Ex1Dom.a) ∨ (xs 0 = Ex1Dom.b ∧ xs 1 = Ex1Dom.a)
    | 2, Ex1Rel2.q => (xs 0 = Ex1Dom.a ∧ xs 1 = Ex1Dom.b) ∨ (xs 0 = Ex1Dom.a ∧ xs 1 = Ex1Dom.a)

/-- Example 1's structure is a typed structure. -/
theorem ex1_isTypedStructure : IsTypedStructure ex1TypeSig Ex1Dom := by
  rw [IsTypedStructure.iff_existsUnique]
  intro d
  refine ⟨(), ?_, fun t _ ↦ Subsingleton.elim t ()⟩
  simp only [TypeSignature.mem_typeInterp_iff, ex1TypeSig]
  trivial

/-- Variable layout $(x, y)$ indexed by `Fin 2`. -/
def ex1Layout : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)

/-- Formula $P(x, y)$ in Example 1. -/
def ex1FormP : ex1Lang.Formula (Fin 2) :=
  ex1P.formula ![Term.var 0, Term.var 1]

/-- Formula $Q(x, y)$ in Example 1. -/
def ex1FormQ : ex1Lang.Formula (Fin 2) :=
  ex1Q.formula ![Term.var 0, Term.var 1]

/-- Formula $F = P(x, y) \land \neg Q(x, y)$ in Example 1 (`main.tex:219`). -/
def ex1FormF : ex1Lang.Formula (Fin 2) :=
  ex1FormP ⊓ ex1FormQ.not

/-- Every formula in `Fin 2` is covered by `ex1Layout`. -/
theorem ex1Layout_covers (φ : ex1Lang.Formula (Fin 2)) : LayoutCovers φ ex1Layout :=
  fun v _ ↦ ⟨v, rfl⟩

/-- Example 1 (`main.tex:222`): $[P(x, y) :: (x, y)]_S = \{(a, a), (b, a)\}$. -/
theorem ex1_satSet_P :
    satSet ex1TypeSig (fun _ : Fin 2 ↦ ()) Ex1Dom ex1FormP ex1Layout (ex1Layout_covers _) =
      {![Ex1Dom.a, Ex1Dom.a], ![Ex1Dom.b, Ex1Dom.a]} := by
  ext d
  have hρ : ∀ i : Fin 2, d (ex1Layout i) = d i := fun _ ↦ rfl
  rw [mem_satSet_iff_realize ex1TypeSig (fun _ : Fin 2 ↦ ()) Ex1Dom hρ, mem_tupleDomain_iff]
  simp only [ex1FormP, Formula.realize_rel, TypeSignature.mem_typeInterp_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hd : d = ![d 0, d 1] := by
    ext i
    refine Fin.cases rfl (Fin.cases rfl (fun j ↦ j.elim0)) i
  cases h0 : d 0 <;> cases h1 : d 1
  all_goals
    rw [hd, h0, h1]
    simp only [ex1TypeSig, ex1P, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change ((True ∧ True) ∧ ((_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _))) ↔ _
    decide

/-- Example 1 (`main.tex:222`): $[\neg Q(x, y) :: (x, y)]_S = \{(b, a), (b, b)\}$. -/
theorem ex1_satSet_notQ :
    satSet ex1TypeSig (fun _ : Fin 2 ↦ ()) Ex1Dom ex1FormQ.not ex1Layout (ex1Layout_covers _) =
      {![Ex1Dom.b, Ex1Dom.a], ![Ex1Dom.b, Ex1Dom.b]} := by
  ext d
  have hρ : ∀ i : Fin 2, d (ex1Layout i) = d i := fun _ ↦ rfl
  rw [mem_satSet_iff_realize ex1TypeSig (fun _ : Fin 2 ↦ ()) Ex1Dom hρ, mem_tupleDomain_iff]
  simp only [ex1FormQ, Formula.realize_not, Formula.realize_rel, TypeSignature.mem_typeInterp_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hd : d = ![d 0, d 1] := by
    ext i
    refine Fin.cases rfl (Fin.cases rfl (fun j ↦ j.elim0)) i
  cases h0 : d 0 <;> cases h1 : d 1
  all_goals
    rw [hd, h0, h1]
    simp only [ex1TypeSig, ex1Q, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change ((True ∧ True) ∧ ¬((_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _))) ↔ _
    decide

/-- Example 1 (`main.tex:226`): $[P(x, y) \land \neg Q(x, y) :: (x, y)]_S = \{(b, a)\}$. -/
theorem ex1_satSet_F :
    satSet ex1TypeSig (fun _ : Fin 2 ↦ ()) Ex1Dom ex1FormF ex1Layout (ex1Layout_covers _) =
      {![Ex1Dom.b, Ex1Dom.a]} := by
  rw [ex1FormF, satSet_inf, ex1_satSet_P, ex1_satSet_notQ]
  ext d
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · have := congrFun h1 0
      rw [h2] at this
      simp at this
    · have := congrFun h1 0
      rw [h2] at this
      simp at this
    · exact h1
    · exact h1
  · intro h
    exact ⟨Or.inr h, Or.inl h⟩

end Example1

/-! ### Example 2 and Section 4 Bit Vector Matrices (`main.tex:393-564`, `638-665`) -/

section Example2

/-- Domain $\{a, b, c\}$ of Example 2 (`main.tex:394`). -/
inductive Ex2Dom : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- Vocabulary of Example 2: unary type `T` and unary predicates `p/1`, `q/1` (`main.tex:394`). -/
@[expose]
def ex2Lang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Fin 3
    | _ => Empty

/-- Type signature of Example 2: relation `0` is type `T`. -/
def ex2TypeSig : TypeSignature ex2Lang Unit where
  typePred _ := (0 : Fin 3)

/-- Unary predicate $p/1$ in Example 2. -/
def ex2P : ex2Lang.Relations 1 := (1 : Fin 3)

/-- Unary predicate $q/1$ in Example 2. -/
def ex2Q : ex2Lang.Relations 1 := (2 : Fin 3)

/-- Structure $S$ of Example 2: $\tau^S = \{a, b, c\}$, $p^S = \{b\}$, $q^S = \{b, c\}$
(`main.tex:394`). -/
local instance instEx2Structure : ex2Lang.Structure Ex2Dom where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, ⟨0, _⟩ => True
    | 1, ⟨1, _⟩ => xs 0 = Ex2Dom.b
    | 1, ⟨2, _⟩ => xs 0 = Ex2Dom.b ∨ xs 0 = Ex2Dom.c

/-- Ordering $a < b < c$ on $\tau^S = \{a, b, c\}$ (`main.tex:394`). -/
def ex2Ord : TypeOrdering ex2TypeSig Ex2Dom where
  size _ := 3
  enum _ :=
    { toFun := fun i ↦
        match i with
        | ⟨0, _⟩ => ⟨Ex2Dom.a, by simp only [TypeSignature.mem_typeInterp_iff, ex2TypeSig]; trivial⟩
        | ⟨1, _⟩ => ⟨Ex2Dom.b, by simp only [TypeSignature.mem_typeInterp_iff, ex2TypeSig]; trivial⟩
        | ⟨2, _⟩ => ⟨Ex2Dom.c, by simp only [TypeSignature.mem_typeInterp_iff, ex2TypeSig]; trivial⟩
      invFun := fun d ↦
        match d.1 with
        | Ex2Dom.a => 0
        | Ex2Dom.b => 1
        | Ex2Dom.c => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun d ↦ by rcases d with ⟨x, hx⟩; cases x <;> rfl }

/-- Layout `(x)` with variable `0 : Fin 2`. -/
def ex2LayoutX : Fin 1 ↪ Fin 2 where
  toFun _ := 0
  inj' _ _ _ := Subsingleton.elim _ _

/-- `1 : Fin 2` is not in the range of `ex2LayoutX`. -/
theorem ex2_one_notMem_X : (1 : Fin 2) ∉ Set.range ex2LayoutX := by
  rintro ⟨i, hi⟩
  change (0 : Fin 2) = 1 at hi
  exact Fin.zero_ne_one hi

/-- Layout `(x, y)` obtained by appending `1 : Fin 2` to `(x)`. -/
def ex2LayoutXY : Fin 2 ↪ Fin 2 :=
  insertLayout ex2LayoutX (Fin.last 1) 1 ex2_one_notMem_X

/-- Layout `(y, x)` obtained by swapping positions `0` and `1` in `(x, y)`. -/
def ex2LayoutYX : Fin 2 ↪ Fin 2 :=
  swapLayout ex2LayoutXY 0 1

/-- Width of layout `(x)` in Example 2 is `3`. -/
private theorem ex2_width_X :
    ex2Ord.layoutWidth (fun _ : Fin 2 ↦ ()) ex2LayoutX = 3 := by
  simp [TypeOrdering.layoutWidth_eq_prod, ex2Ord]

/-- Width of layout `(x, y)` in Example 2 is `9`. -/
private theorem ex2_width_XY :
    ex2Ord.layoutWidth (fun _ : Fin 2 ↦ ()) ex2LayoutXY = 9 := by
  simp [TypeOrdering.layoutWidth_eq_prod, ex2Ord]

/-- Width of layout `(y, x)` in Example 2 is `9`. -/
private theorem ex2_width_YX :
    ex2Ord.layoutWidth (fun _ : Fin 2 ↦ ()) ex2LayoutYX = 9 := by
  simp [TypeOrdering.layoutWidth_eq_prod, ex2Ord]

/-- Explicit `Fin 3` tuple encoding for layout `(x)` in Example 2. -/
def ex2EncX : tupleDomain ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2LayoutX ≃ Fin 3 :=
  (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutX).trans (finCongr ex2_width_X)

/-- Explicit `Fin 9` tuple encoding for layout `(x, y)` in Example 2. -/
def ex2EncXY : tupleDomain ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2LayoutXY ≃ Fin 9 :=
  (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutXY).trans (finCongr ex2_width_XY)

/-- Explicit `Fin 9` tuple encoding for layout `(y, x)` in Example 2. -/
def ex2EncYX : tupleDomain ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2LayoutYX ≃ Fin 9 :=
  (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutYX).trans (finCongr ex2_width_YX)

/-- Transfer `RepresentsSatSet` across a width equality `finCongr`. -/
private theorem representsSatSet_trans_finCongr {L : Language} {ι V D : Type*} [L.Structure D]
    {T : TypeSignature L ι} {varType : V → ι} {n W W' : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv : BitVec W}
    (hW : W = W') (h : RepresentsSatSet enc S bv) :
    RepresentsSatSet (enc.trans (finCongr hW)) S (bv.cast hW) := by
  subst hW
  simpa using h

/-- Transfer `RepresentsSatSet` back across `finCongr`. -/
private theorem representsSatSet_of_trans_finCongr {L : Language} {ι V D : Type*} [L.Structure D]
    {T : TypeSignature L ι} {varType : V → ι} {n W W' : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv : BitVec W'}
    (hW : W = W') (h : RepresentsSatSet (enc.trans (finCongr hW)) S bv) :
    RepresentsSatSet enc S (bv.cast hW.symm) := by
  subst hW
  simpa using h

/-- Formula $p(x)$ in Example 2. -/
def ex2FormP : ex2Lang.Formula (Fin 2) := ex2P.formula₁ (Term.var 0)

/-- Formula $q(x)$ in Example 2. -/
def ex2FormQ : ex2Lang.Formula (Fin 2) := ex2Q.formula₁ (Term.var 0)

/-- Formula $p(y)$ in Section 4 (`main.tex:508`). -/
def ex2FormPY : ex2Lang.Formula (Fin 2) := ex2P.formula₁ (Term.var 1)

/-- `ex2LayoutX` covers `ex2FormP`. -/
theorem ex2_covers_P : LayoutCovers ex2FormP ex2LayoutX := by
  intro v hv
  simp only [ex2FormP, Relations.formula₁, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨i, hi⟩ := hv
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  simp only [Matrix.cons_val_zero, Term.relabel, Term.varFinsetLeft, Finset.mem_singleton] at hi
  exact ⟨0, hi.symm⟩

/-- `ex2LayoutX` covers `ex2FormQ`. -/
theorem ex2_covers_Q : LayoutCovers ex2FormQ ex2LayoutX := by
  intro v hv
  simp only [ex2FormQ, Relations.formula₁, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨i, hi⟩ := hv
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  simp only [Matrix.cons_val_zero, Term.relabel, Term.varFinsetLeft, Finset.mem_singleton] at hi
  exact ⟨0, hi.symm⟩

/-- `ex2LayoutXY` covers `ex2FormQ`. -/
theorem ex2_covers_Q_XY : LayoutCovers ex2FormQ ex2LayoutXY :=
  ex2_covers_Q.insertLayout (Fin.last 1) 1 ex2_one_notMem_X

/-- `ex2LayoutYX` covers `ex2FormQ`. -/
theorem ex2_covers_Q_YX : LayoutCovers ex2FormQ ex2LayoutYX :=
  ex2_covers_Q_XY.swapLayout 0 1

/-- `ex2LayoutYX` covers `ex2FormPY`. -/
theorem ex2_covers_PY_YX : LayoutCovers ex2FormPY ex2LayoutYX := by
  intro v hv
  simp only [ex2FormPY, Relations.formula₁, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨i, hi⟩ := hv
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  simp only [Matrix.cons_val_zero, Term.relabel, Term.varFinsetLeft, Finset.mem_singleton] at hi
  refine ⟨0, ?_⟩
  simp [ex2LayoutYX, ex2LayoutXY, hi]

/-- Index of an `Ex2Dom` element under `ex2Ord`. -/
private def ex2DomIdx : Ex2Dom → ℕ
  | Ex2Dom.a => 0
  | Ex2Dom.b => 1
  | Ex2Dom.c => 2

/-- Explicit coordinate values of `(ex2Ord.enum ()).symm`. -/
private theorem ex2Ord_enum_symm_val (x : Ex2Dom) (hx : x ∈ ex2TypeSig.typeInterp Ex2Dom ()) :
    ((ex2Ord.enum ()).symm ⟨x, hx⟩ : ℕ) = ex2DomIdx x := by
  cases x <;> rfl

/-- Example 2 (`main.tex:397`): bit vector `[0, 1, 0]` (`0b010#3`, LSB = `a`, MSB = `c`)
represents $[p(x) :: (x)]_S = \{b\}$. -/
theorem ex2_bv_p :
    RepresentsSatSet ex2EncX
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormP ex2LayoutX ex2_covers_P)
      (0b010#3) := by
  rw [representsSatSet_iff]
  refine ⟨satSet_subset_tupleDomain _ _ _ _ _ _, fun k ↦ ?_⟩
  obtain ⟨d, rfl⟩ := ex2EncX.surjective k
  simp only [Equiv.symm_apply_apply]
  have hρ : ∀ i : Fin 1, (fun _ : Fin 2 ↦ d.1 0) (ex2LayoutX i) = d.1 i := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  have hmem : d.1 ∈ satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormP ex2LayoutX
      ex2_covers_P ↔ d.1 0 = Ex2Dom.b := by
    rw [mem_satSet_iff, realize_restrictToLayout_iff ex2FormP ex2LayoutX ex2_covers_P
      (ρ := fun _ ↦ d.1 0) hρ]
    simp only [d.2, true_and, ex2FormP, ex2P]
    rfl
  rw [hmem, ← BitVec.getLsbD_eq_getElem]
  have hx0 : d.1 0 ∈ ex2TypeSig.typeInterp Ex2Dom () := (mem_tupleDomain_iff.mp d.2) 0
  have hval : (ex2EncX d : ℕ) = ((ex2Ord.enum ()).symm ⟨d.1 0, hx0⟩ : ℕ) := by
    rw [ex2EncX, Equiv.trans_apply, TypeOrdering.tupleDomainEquiv_apply]
    change (finPiFinEquiv (ex2Ord.coordsEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutX d) : ℕ) = _
    simp [finPiFinEquiv_apply]
  rw [hval, ex2Ord_enum_symm_val]
  cases d.1 0 <;> decide

/-- Example 2 (`main.tex:399`): bit vector `[0, 1, 1]` (`0b110#3`, LSB = `a`, MSB = `c`)
represents $[q(x) :: (x)]_S = \{b, c\}$. -/
theorem ex2_bv_q :
    RepresentsSatSet ex2EncX
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormQ ex2LayoutX ex2_covers_Q)
      (0b110#3) := by
  rw [representsSatSet_iff]
  refine ⟨satSet_subset_tupleDomain _ _ _ _ _ _, fun k ↦ ?_⟩
  obtain ⟨d, rfl⟩ := ex2EncX.surjective k
  simp only [Equiv.symm_apply_apply]
  have hρ : ∀ i : Fin 1, (fun _ : Fin 2 ↦ d.1 0) (ex2LayoutX i) = d.1 i := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  have hmem : d.1 ∈ satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormQ ex2LayoutX
      ex2_covers_Q ↔ d.1 0 = Ex2Dom.b ∨ d.1 0 = Ex2Dom.c := by
    rw [mem_satSet_iff, realize_restrictToLayout_iff ex2FormQ ex2LayoutX ex2_covers_Q
      (ρ := fun _ ↦ d.1 0) hρ]
    simp only [d.2, true_and, ex2FormQ, ex2Q]
    rfl
  rw [hmem, ← BitVec.getLsbD_eq_getElem]
  have hx0 : d.1 0 ∈ ex2TypeSig.typeInterp Ex2Dom () := (mem_tupleDomain_iff.mp d.2) 0
  have hval : (ex2EncX d : ℕ) = ((ex2Ord.enum ()).symm ⟨d.1 0, hx0⟩ : ℕ) := by
    rw [ex2EncX, Equiv.trans_apply, TypeOrdering.tupleDomainEquiv_apply]
    change (finPiFinEquiv (ex2Ord.coordsEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutX d) : ℕ) = _
    simp [finPiFinEquiv_apply]
  rw [hval, ex2Ord_enum_symm_val]
  cases d.1 0 <;> decide

/-- Example 2 (`main.tex:396-402`): `[0 1 0] ||| [0 1 1] = [0 1 1]` represents
$[p(x) \lor q(x) :: (x)]_S = \{b, c\}$. -/
theorem ex2_bv_porq :
    RepresentsSatSet ex2EncX
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom (ex2FormP ⊔ ex2FormQ) ex2LayoutX
        (layoutCovers_sup_iff.mpr ⟨ex2_covers_P, ex2_covers_Q⟩))
      (0b110#3) := by
  rw [satSet_sup]
  have hor := ex2_bv_p.or ex2_bv_q
  simpa using hor

/-- Section 4 (`main.tex:405-450`): adding variable $y$ to $q(x) :: (x)$ copies `[0, 1, 1]`
three times to produce the $3 \times 3$ bit matrix `0b110110110#9` for $q(x) :: (x, y)$. -/
theorem ex2_bv_q_xy :
    RepresentsSatSet ex2EncXY
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormQ ex2LayoutXY ex2_covers_Q_XY)
      (0b110110110#9) := by
  have hq0 := representsSatSet_of_trans_finCongr ex2_width_X ex2_bv_q
  have hadd0 := representsSatSet_bvAddVar
    (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutX)
    (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ())
      (insertLayout ex2LayoutX (Fin.last 1) 1 ex2_one_notMem_X))
    hq0
  have hW : ex2Ord.layoutWidth (fun _ : Fin 2 ↦ ())
      (insertLayout ex2LayoutX (Fin.last 1) 1 ex2_one_notMem_X) = 9 := ex2_width_XY
  have hadd1 := representsSatSet_trans_finCongr hW hadd0
  have hrep : (bvAddVar (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutX)
      (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ())
        (insertLayout ex2LayoutX (Fin.last 1) 1 ex2_one_notMem_X))
      ((0b110#3).cast ex2_width_X.symm)).cast hW = 0b110110110#9 := by
    rw [bvAddVar_last_eq_replicate ex2Ord ex2LayoutX 1 ex2_one_notMem_X
      ((0b110#3).cast ex2_width_X.symm)]
    apply BitVec.eq_of_getElem_eq
    intro k hk
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_cast, BitVec.getLsbD_cast,
      BitVec.getLsbD_replicate, BitVec.getLsbD_cast, ← BitVec.getLsbD_eq_getElem]
    rw [ex2_width_X]
    have hs : ex2Ord.size () = 3 := rfl
    rw [hs]
    have hk9 : k < 9 := hk
    interval_cases k <;> rfl
  rwa [hrep] at hadd1

/-- Section 4 (`main.tex:452-505`): swapping $(x, y)$ to $(y, x)$ transposes the $3 \times 3$
bit matrix of $q(x)$ from `0b110110110#9` to `0b111111000#9`. -/
theorem ex2_bv_q_yx :
    RepresentsSatSet ex2EncYX
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormQ ex2LayoutYX ex2_covers_Q_YX)
      (0b111111000#9) := by
  have hxy0 := representsSatSet_of_trans_finCongr ex2_width_XY ex2_bv_q_xy
  have hswap0 := representsSatSet_bvSwapVars
    (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutXY)
    (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) (swapLayout ex2LayoutXY 0 1))
    hxy0
  have hW : ex2Ord.layoutWidth (fun _ : Fin 2 ↦ ()) (swapLayout ex2LayoutXY 0 1) = 9 := ex2_width_YX
  have hswap1 := representsSatSet_trans_finCongr hW hswap0
  have hval : (bvSwapVars (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutXY)
      (ex2Ord.tupleDomainEquiv (fun _ : Fin 2 ↦ ()) (swapLayout ex2LayoutXY 0 1))
      ((0b110110110#9).cast ex2_width_XY.symm)).cast hW = 0b111111000#9 := by
    apply BitVec.eq_of_getElem_eq
    intro k hk
    have hk9 : k < 9 := hk
    have hc : ∃ (c₀ : Fin 3) (c₁ : Fin 3), k = c₁.val + c₀.val * 3 :=
      ⟨⟨k / 3, by omega⟩, ⟨k % 3, by omega⟩, by dsimp; omega⟩
    obtain ⟨c₀, c₁, rfl⟩ := hc
    have htr := bvSwapVars_finTwo_transpose ex2Ord ex2LayoutXY
      ((0b110110110#9).cast ex2_width_XY.symm) c₀ c₁
    have hs : ex2Ord.size () = 3 := rfl
    dsimp only at htr
    simp only [hs] at htr
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_cast, BitVec.getLsbD_eq_getElem (hW ▸ hk),
      htr, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_cast, ← BitVec.getLsbD_eq_getElem]
    fin_cases c₀ <;> fin_cases c₁ <;> rfl
  rwa [hval] at hswap1

/-- Section 4 (`main.tex:508-564`): bit matrix for $p(y) :: (y, x)$ is `0b010010010#9`. -/
theorem ex2_bv_py_yx :
    RepresentsSatSet ex2EncYX
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormPY ex2LayoutYX ex2_covers_PY_YX)
      (0b010010010#9) := by
  rw [representsSatSet_iff]
  refine ⟨satSet_subset_tupleDomain _ _ _ _ _ _, fun k ↦ ?_⟩
  obtain ⟨d, rfl⟩ := ex2EncYX.surjective k
  simp only [Equiv.symm_apply_apply]
  have hρ : ∀ i : Fin 2, (fun j : Fin 2 ↦ if j = 1 then d.1 0 else d.1 1) (ex2LayoutYX i) =
      d.1 i := fun i ↦ by
    have h0 : ex2LayoutYX 0 = 1 := by
      rw [ex2LayoutYX, swapLayout_apply, Equiv.swap_apply_left, ex2LayoutXY]
      exact insertLayout_apply_same ex2LayoutX (Fin.last 1) 1 ex2_one_notMem_X
    have h1 : ex2LayoutYX 1 = 0 := by
      have hsucc : (0 : Fin 2) = (Fin.last 1).succAbove 0 := rfl
      rw [ex2LayoutYX, swapLayout_apply, Equiv.swap_apply_right, ex2LayoutXY, hsucc,
        insertLayout_apply_succAbove]
      rfl
    fin_cases i
    · simp [h0]
    · simp [h1]
  have hmem : d.1 ∈ satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom ex2FormPY ex2LayoutYX
      ex2_covers_PY_YX ↔ d.1 0 = Ex2Dom.b := by
    rw [mem_satSet_iff, realize_restrictToLayout_iff ex2FormPY ex2LayoutYX ex2_covers_PY_YX
      (ρ := fun j ↦ if j = 1 then d.1 0 else d.1 1) hρ]
    simp only [d.2, true_and, ex2FormPY, ex2P]
    rfl
  rw [hmem, ← BitVec.getLsbD_eq_getElem]
  have hx0 : d.1 0 ∈ ex2TypeSig.typeInterp Ex2Dom () := (mem_tupleDomain_iff.mp d.2) 0
  have hx1 : d.1 1 ∈ ex2TypeSig.typeInterp Ex2Dom () := (mem_tupleDomain_iff.mp d.2) 1
  have hval : (ex2EncYX d : ℕ) =
      ((ex2Ord.enum ()).symm ⟨d.1 0, hx0⟩ : ℕ) +
      ((ex2Ord.enum ()).symm ⟨d.1 1, hx1⟩ : ℕ) * 3 := by
    rw [ex2EncYX, Equiv.trans_apply, TypeOrdering.tupleDomainEquiv_apply]
    change (finPiFinEquiv (ex2Ord.coordsEquiv (fun _ : Fin 2 ↦ ()) ex2LayoutYX d) : ℕ) = _
    rw [finPiFinEquiv_apply, Fin.sum_univ_two]
    have hs : ex2Ord.size () = 3 := rfl
    have hp0 : (∏ j : Fin (0 : Fin 2).val, ex2Ord.size ()) = 1 := Fin.prod_univ_zero _
    have hp1 : (∏ j : Fin (1 : Fin 2).val, ex2Ord.size ()) = 3 := by
      simp [hs]
    simp only [TypeOrdering.coordsEquiv_apply, hp0, hp1, mul_one]
  rw [hval, ex2Ord_enum_symm_val, ex2Ord_enum_symm_val]
  cases d.1 0 <;> cases d.1 1 <;> decide

/-- Section 4 (`main.tex:508-564`): bitwise AND of `0b010010010#9` and `0b111111000#9` yields
`0b010010000#9`, representing $[(p(y) \land q(x)) :: (y, x)]_S = \{(b, b), (b, c)\}$. -/
theorem ex2_bv_py_and_qx :
    RepresentsSatSet ex2EncYX
      (satSet ex2TypeSig (fun _ : Fin 2 ↦ ()) Ex2Dom (ex2FormPY ⊓ ex2FormQ) ex2LayoutYX
        (layoutCovers_inf_iff.mpr ⟨ex2_covers_PY_YX, ex2_covers_Q_YX⟩))
      (0b010010000#9) := by
  rw [satSet_inf]
  have hand := ex2_bv_py_yx.and ex2_bv_q_yx
  simpa using hand

/-- Section 4 (`main.tex:638-665`): collapsing the $y$-axis of the $3 \times 3$ bit matrix
`[[1,1,1], [1,0,0], [1,1,0]]` (`0b011001111#9`, rows LSB-to-MSB) via `bvAllSliceFold` yields
`[1, 0, 0]` (`0b001#3`). -/
theorem ex2_bv_forall_elim :
    (bvAllSliceFold 3 (0b011001111#9) : BitVec 3) = 0b001#3 := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [getElem_bvAllSliceFold, ← BitVec.getLsbD_eq_getElem]
  interval_cases k <;> decide

end Example2

/-! ### Example 3 (`main.tex:686-695`): Quantification Splitting & Grounding -/

section Example3

/-- Interpreted unary predicate symbols $T/1$ and $P/1$ of Example 3 (`main.tex:687-689`). -/
inductive Ex3Rel0 : Type
  | typeT
  | predP
  deriving DecidableEq

/-- Uninterpreted unary predicate symbol $Q/1$ of Example 3 (`main.tex:687-689`). -/
inductive Ex3Rel1 : Type
  | predQ
  deriving DecidableEq

/-- Interpreted vocabulary of Example 3: unary type `T` and unary predicate `P/1`
(`main.tex:687-689`). -/
@[expose]
def ex3L0 : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Ex3Rel0
    | _ => Empty

/-- Uninterpreted vocabulary of Example 3: unary predicate `Q/1` (`main.tex:687-689`). -/
@[expose]
def ex3L1 : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Ex3Rel1
    | _ => Empty

/-- Type signature for Example 3 (`T` is `Ex3Rel0.typeT` in `ex3L0`). -/
def ex3TypeSig : TypeSignature ex3L0 Unit where
  typePred _ := Ex3Rel0.typeT

/-- Interpreted predicate $P/1$ in Example 3. -/
def ex3P : ex3L0.Relations 1 := Ex3Rel0.predP

/-- Uninterpreted predicate $Q/1$ in Example 3. -/
def ex3Q : ex3L1.Relations 1 := Ex3Rel1.predQ

/-- Single-variable layout `(x)` on `Unit`. -/
def ex3Layout : Fin 1 ↪ Unit where
  toFun _ := ()
  inj' _ _ _ := Subsingleton.elim _ _

/-- Interpreted subformula $\gamma_0 = P(x)$. -/
def ex3Gamma : Fin 1 → ex3L0.Formula Unit := fun _ ↦ ex3P.formula₁ (Term.var ())

/-- Context $C = \mathrm{slot}_0 \lor Q(x)$ representing $P(x) \lor Q(x)$ (`main.tex:690`). -/
def ex3Context : (ex3L1.sum (slotLang 1)).Formula Unit :=
  slotAtom 1 0 ⊔ (LHom.sumInl : ex3L1 →ᴸ ex3L1.sum (slotLang 1)).onFormula
    (ex3Q.formula₁ (Term.var ()))

/-- Formula $Q(x)$ in `ex3L1`. -/
def ex3FormQ : ex3L1.Formula Unit := ex3Q.formula₁ (Term.var ())

/-- `ex3Layout` covers any formula over `Unit`. -/
theorem ex3Layout_covers {L : Language} (φ : L.Formula Unit) : LayoutCovers φ ex3Layout :=
  fun v _ ↦ ⟨0, Subsingleton.elim _ v⟩

/-- Example 3 (`main.tex:686-695`): for ANY structure `S₀` interpreting `T` and `P` and ANY
bit vector `bvP` representing $[P(x) :: (x)]_{S_0}$, grounding
$\forall x : \neg P(x) \Rightarrow Q(x)$ via `~~~bvP` is an exact Model Expansion grounding for
$F = \forall x : P(x) \lor Q(x)$. -/
theorem ex3_isGroundingFor {D : Type*} [S₀ : ex3L0.Structure D] {W : ℕ}
    (enc : tupleDomain ex3TypeSig (fun _ : Unit ↦ ()) D ex3Layout ≃ Fin W)
    {bvP : BitVec W}
    (hbvP : RepresentsSatSet enc
      (satSet ex3TypeSig (fun _ : Unit ↦ ()) D (ex3Gamma 0) ex3Layout (ex3Layout_covers _)) bvP) :
    IsGroundingFor
      (typedAlls (ex3TypeSig.map (LHom.sumInl : ex3L0 →ᴸ ex3L0.sum ex3L1)) (fun _ : Unit ↦ ())
        (substSlots (fun i ↦ LHom.sumInl.onFormula (ex3Gamma i))
          (liftContext (L₀ := ex3L0) ex3Context))
        ex3Layout
        (((ex3Layout_covers ex3Context).liftContext).substSlots
          fun i ↦ (ex3Layout_covers (ex3Gamma i)).onFormula LHom.sumInl))
      D
      (groundForallBv enc (~~~bvP) ex3FormQ (ex3Layout_covers _)) := by
  have hnotP : RepresentsSatSet enc
      (satSet ex3TypeSig (fun _ : Unit ↦ ()) D (ex3Gamma 0).not ex3Layout (ex3Layout_covers _))
      (~~~bvP) := by
    rw [satSet_not]
    exact hbvP.not
  have hgrd := isGroundingFor_groundForallBv enc (ex3Gamma 0).not (ex3Layout_covers _)
    ex3FormQ (ex3Layout_covers _) hnotP
  rw [isGroundingFor_iff]
  intro S₁
  rw [(isGroundingFor_iff.mp hgrd) S₁,
    quantSplit_forall ex3TypeSig (fun _ : Unit ↦ ()) D S₁ ex3Context ex3Gamma ex3Layout
      (ex3Layout_covers _) (fun _ ↦ ex3Layout_covers _)]
  let _ : (ex3L0.sum ex3L1).Structure D := @Language.sumStructure ex3L0 ex3L1 D S₀ S₁
  change D ⊨ typedAlls _ _ _ _ _ ↔ ∀ b, D ⊨ typedAlls _ _ _ _ _
  simp only [realize_typedAlls]
  constructor
  · intro h b d hd
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl (signConj ex3Gamma b) ex3Layout
        (layoutCovers_signConj (fun _ ↦ ex3Layout_covers _) b),
      realize_restrictToLayout_onFormula LHom.sumInr (substSlotsBool b ex3Context) ex3Layout
        ((ex3Layout_covers ex3Context).substSlotsBool b),
      realize_restrictToLayout_signConj ex3Gamma ex3Layout (fun _ ↦ ex3Layout_covers _)]
    intro hb
    cases hb0 : b 0 with
    | true =>
      -- On branch `b 0 = true`, `substSlotsBool b ex3Context = ⊤ ⊔ Q(x)` is tautologically true.
      rw [realize_restrictToLayout_iff _ ex3Layout _ (ρ := fun _ ↦ d 0) (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)]
      simp [ex3Context, LHom.onFormula, hb0]
    | false =>
      -- On branch `b 0 = false`, `¬ P(x)` holds, so `Q(x)` follows from `h d hd`.
      have hstep := h d hd
      rw [realize_restrictToLayout_imp,
        realize_restrictToLayout_onFormula LHom.sumInl (ex3Gamma 0).not ex3Layout
          (ex3Layout_covers _),
        realize_restrictToLayout_onFormula LHom.sumInr ex3FormQ ex3Layout (ex3Layout_covers _),
        realize_restrictToLayout_not] at hstep
      have hnot : ¬(restrictToLayout (ex3Gamma 0) ex3Layout (ex3Layout_covers _)).Realize d := by
        have h0 := hb 0
        rw [hb0] at h0
        simpa using h0
      have hQd := hstep hnot
      rw [realize_restrictToLayout_iff _ ex3Layout _ (ρ := fun _ ↦ d 0) (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)] at hQd ⊢
      simp only [ex3Context, LHom.onFormula, substSlotsBool_sup, substSlotsBool_slotAtom,
        substSlotsBool_onBoundedFormula_sumInl, hb0, Bool.false_eq_true, ↓reduceIte,
        Formula.realize_sup, Formula.realize_bot, false_or]
      exact hQd
  · intro h d hd
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl (ex3Gamma 0).not ex3Layout
        (ex3Layout_covers _),
      realize_restrictToLayout_onFormula LHom.sumInr ex3FormQ ex3Layout (ex3Layout_covers _),
      realize_restrictToLayout_not]
    intro hnotP'
    have hstep := h (fun _ ↦ false) d hd
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl (signConj ex3Gamma (fun _ ↦ false)) ex3Layout
        (layoutCovers_signConj (fun _ ↦ ex3Layout_covers _) (fun _ ↦ false)),
      realize_restrictToLayout_onFormula LHom.sumInr (substSlotsBool (fun _ ↦ false) ex3Context)
        ex3Layout ((ex3Layout_covers ex3Context).substSlotsBool (fun _ ↦ false)),
      realize_restrictToLayout_signConj ex3Gamma ex3Layout (fun _ ↦ ex3Layout_covers _)] at hstep
    have hb : ∀ i : Fin 1, false = true ↔
        (restrictToLayout (ex3Gamma i) ex3Layout (ex3Layout_covers _)).Realize d := by
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simpa using hnotP'
    have hQ := hstep hb
    rw [realize_restrictToLayout_iff _ ex3Layout _ (ρ := fun _ ↦ d 0) (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)] at hQ ⊢
    simp only [ex3Context, LHom.onFormula, substSlotsBool_sup, substSlotsBool_slotAtom,
      substSlotsBool_onBoundedFormula_sumInl, Bool.false_eq_true, ↓reduceIte,
      Formula.realize_sup, Formula.realize_bot, false_or] at hQ
    exact hQ

end Example3

/-! ### Non-degenerate multi-sorted joint non-vacuity witness -/

section MultiTypeWitness

/-- Five-element domain partitioned into two nontrivial types: `a₀, a₁` of type `false` (size 2)
and `b₀, b₁, b₂` of type `true` (size 3). -/
inductive MultiDom : Type
  | a₀ | a₁ | b₀ | b₁ | b₂
  deriving DecidableEq

/-- `Fintype` instance for `MultiDom`. -/
local instance instFintypeMultiDom : Fintype MultiDom where
  elems := {MultiDom.a₀, MultiDom.a₁, MultiDom.b₀, MultiDom.b₁, MultiDom.b₂}
  complete x := by cases x <;> simp

/-- Interpreted vocabulary with 2 unary types (`Bool`) and 1 binary predicate `R/2`. -/
@[expose]
def multiL0 : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Bool
    | 2 => Unit
    | _ => Empty

/-- Uninterpreted vocabulary with 1 binary predicate `Q/2`. -/
@[expose]
def multiL1 : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- Two-type signature (`false` = `A`, `true` = `B`). -/
def multiTypeSig : TypeSignature multiL0 Bool where
  typePred t := t

/-- Interpreted structure on `MultiDom`: type `false` = `{a₀, a₁}`, type `true` = `{b₀, b₁, b₂}`,
relation `R` = `{(a₀, b₀), (a₀, b₂), (a₁, b₁)}`. -/
local instance instMultiS0 : multiL0.Structure MultiDom where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, false => xs 0 = MultiDom.a₀ ∨ xs 0 = MultiDom.a₁
    | 1, true => xs 0 = MultiDom.b₀ ∨ xs 0 = MultiDom.b₁ ∨ xs 0 = MultiDom.b₂
    | 2, () => (xs 0 = MultiDom.a₀ ∧ (xs 1 = MultiDom.b₀ ∨ xs 1 = MultiDom.b₂)) ∨
        (xs 0 = MultiDom.a₁ ∧ xs 1 = MultiDom.b₁)

/-- Explicit `TypeOrdering` of sizes `2` and `3` for `MultiDom`. -/
def multiOrd : TypeOrdering multiTypeSig MultiDom where
  size
    | false => 2
    | true => 3
  enum
    | false =>
      { toFun := fun i ↦
          match i with
          | ⟨0, _⟩ => ⟨MultiDom.a₀, by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨MultiDom.a₁, by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inr rfl⟩
        invFun := fun d ↦
          match d with
          | ⟨MultiDom.a₀, _⟩ => 0
          | ⟨MultiDom.a₁, _⟩ => 1
          | ⟨MultiDom.b₀, h⟩ => False.elim <| by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at h
              change MultiDom.b₀ = MultiDom.a₀ ∨ MultiDom.b₀ = MultiDom.a₁ at h
              rcases h with h | h <;> cases h
          | ⟨MultiDom.b₁, h⟩ => False.elim <| by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at h
              change MultiDom.b₁ = MultiDom.a₀ ∨ MultiDom.b₁ = MultiDom.a₁ at h
              rcases h with h | h <;> cases h
          | ⟨MultiDom.b₂, h⟩ => False.elim <| by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at h
              change MultiDom.b₂ = MultiDom.a₀ ∨ MultiDom.b₂ = MultiDom.a₁ at h
              rcases h with h | h <;> cases h
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun d ↦ by
          rcases d with ⟨x, hx⟩
          simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at hx
          change x = MultiDom.a₀ ∨ x = MultiDom.a₁ at hx
          cases x
          · rfl
          · rfl
          · rcases hx with h | h <;> cases h
          · rcases hx with h | h <;> cases h
          · rcases hx with h | h <;> cases h }
    | true =>
      { toFun := fun i ↦
          match i with
          | ⟨0, _⟩ => ⟨MultiDom.b₀, by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨MultiDom.b₁, by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]
              exact Or.inr (Or.inl rfl)⟩
          | ⟨2, _⟩ => ⟨MultiDom.b₂, by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]
              exact Or.inr (Or.inr rfl)⟩
        invFun := fun d ↦
          match d with
          | ⟨MultiDom.b₀, _⟩ => 0
          | ⟨MultiDom.b₁, _⟩ => 1
          | ⟨MultiDom.b₂, _⟩ => 2
          | ⟨MultiDom.a₀, h⟩ => False.elim <| by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at h
              change MultiDom.a₀ = MultiDom.b₀ ∨ MultiDom.a₀ = MultiDom.b₁ ∨
                MultiDom.a₀ = MultiDom.b₂ at h
              rcases h with h | h | h <;> cases h
          | ⟨MultiDom.a₁, h⟩ => False.elim <| by
              simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at h
              change MultiDom.a₁ = MultiDom.b₀ ∨ MultiDom.a₁ = MultiDom.b₁ ∨
                MultiDom.a₁ = MultiDom.b₂ at h
              rcases h with h | h | h <;> cases h
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun d ↦ by
          rcases d with ⟨x, hx⟩
          simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at hx
          change x = MultiDom.b₀ ∨ x = MultiDom.b₁ ∨ x = MultiDom.b₂ at hx
          cases x
          · rcases hx with h | h | h <;> cases h
          · rcases hx with h | h | h <;> cases h
          · rfl
          · rfl
          · rfl }

/-- Width of the two-sorted `(A, B)` layout on `MultiDom` is `2 * 3 = 6`. -/
private theorem multi_width :
    multiOrd.layoutWidth (fun i : Fin 2 ↦ i = 1) (Function.Embedding.refl (Fin 2)) = 6 := by
  simp [TypeOrdering.layoutWidth_eq_prod, Fin.prod_univ_two, multiOrd]

/-- Explicit `Fin 6` tuple encoding for `MultiDom`. -/
def multiEnc :
    tupleDomain multiTypeSig (fun i : Fin 2 ↦ i = 1) MultiDom (Function.Embedding.refl (Fin 2)) ≃
      Fin 6 :=
  (multiOrd.tupleDomainEquiv (fun i : Fin 2 ↦ i = 1) (Function.Embedding.refl (Fin 2))).trans
    (finCongr multi_width)

/-- Index of a type-`false` `MultiDom` element under `multiOrd`. -/
private def multiDomIdxFalse : MultiDom → ℕ
  | MultiDom.a₀ => 0
  | MultiDom.a₁ => 1
  | _ => 0

/-- Index of a type-`true` `MultiDom` element under `multiOrd`. -/
private def multiDomIdxTrue : MultiDom → ℕ
  | MultiDom.b₀ => 0
  | MultiDom.b₁ => 1
  | MultiDom.b₂ => 2
  | _ => 0

/-- Explicit coordinate values of `(multiOrd.enum false).symm`. -/
private theorem multiOrd_enum_false_symm_val (x : MultiDom)
    (hx : x ∈ multiTypeSig.typeInterp MultiDom false) :
    ((multiOrd.enum false).symm ⟨x, hx⟩ : ℕ) = multiDomIdxFalse x := by
  have hx' : x = MultiDom.a₀ ∨ x = MultiDom.a₁ :=
    (TypeSignature.mem_typeInterp_iff _).mp hx
  cases x
  · rfl
  · rfl
  · rcases hx' with h | h <;> cases h
  · rcases hx' with h | h <;> cases h
  · rcases hx' with h | h <;> cases h

/-- Explicit coordinate values of `(multiOrd.enum true).symm`. -/
private theorem multiOrd_enum_true_symm_val (x : MultiDom)
    (hx : x ∈ multiTypeSig.typeInterp MultiDom true) :
    ((multiOrd.enum true).symm ⟨x, hx⟩ : ℕ) = multiDomIdxTrue x := by
  have hx' : x = MultiDom.b₀ ∨ x = MultiDom.b₁ ∨ x = MultiDom.b₂ :=
    (TypeSignature.mem_typeInterp_iff _).mp hx
  cases x
  · rcases hx' with h | h | h <;> cases h
  · rcases hx' with h | h | h <;> cases h
  · rfl
  · rfl
  · rfl

/-- Every `Fin 2`-formula is covered by `Function.Embedding.refl (Fin 2)`. -/
theorem multiLayout_covers {L : Language} (φ : L.Formula (Fin 2)) :
    LayoutCovers φ (Function.Embedding.refl (Fin 2)) :=
  fun v _ ↦ ⟨v, rfl⟩

/-- Joint non-vacuity witness on a genuinely multi-sorted finite structure ($|T_0| = 2$,
$|T_1| = 3$, $|D| = 5$): inhabits `IsTypedStructure`, nontrivial `RepresentsSatSet` of width
$2 \times 3 = 6$ with a proper nonempty satisfying set, and `IsGroundingFor` with both a
satisfying and a falsifying model expansion. -/
theorem multiType_joint_nonvacuity :
    IsTypedStructure multiTypeSig MultiDom ∧
    multiOrd.layoutWidth (fun i : Fin 2 ↦ i = 1) (Function.Embedding.refl (Fin 2)) = 6 ∧
    ∃ (bv : BitVec 6) (ψ : multiL1[[MultiDom]].Sentence),
      RepresentsSatSet multiEnc
        (satSet multiTypeSig (fun i : Fin 2 ↦ i = 1) MultiDom
          (Relations.formula (L := multiL0) (n := 2) () ![Term.var 0, Term.var 1])
          (Function.Embedding.refl (Fin 2)) (multiLayout_covers _))
        bv ∧
      bv ≠ 0#6 ∧ bv ≠ BitVec.allOnes 6 ∧
      IsGroundingFor
        (typedAlls (multiTypeSig.map (LHom.sumInl : multiL0 →ᴸ multiL0.sum multiL1))
          (fun i : Fin 2 ↦ i = 1)
          ((LHom.sumInl.onFormula
              (Relations.formula (L := multiL0) (n := 2) () ![Term.var 0, Term.var 1])).imp
            (LHom.sumInr.onFormula
              (Relations.formula (L := multiL1) (n := 2) () ![Term.var 0, Term.var 1])))
          (Function.Embedding.refl (Fin 2))
          (layoutCovers_imp_iff.mpr
            ⟨(multiLayout_covers _).onFormula LHom.sumInl,
             (multiLayout_covers _).onFormula LHom.sumInr⟩))
        MultiDom ψ ∧
      (∃ S₁ : multiL1.Structure MultiDom,
        @Sentence.Realize multiL1[[MultiDom]] MultiDom
          (@Language.withConstantsSelfStructure multiL1 MultiDom S₁) ψ) ∧
      (∃ S₁ : multiL1.Structure MultiDom,
        ¬@Sentence.Realize multiL1[[MultiDom]] MultiDom
          (@Language.withConstantsSelfStructure multiL1 MultiDom S₁) ψ) := by
  have htyped : IsTypedStructure multiTypeSig MultiDom := by
    rw [IsTypedStructure.iff_existsUnique]
    intro d
    cases d
    · refine ⟨false, by
        simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inl rfl,
        fun t ht ↦ ?_⟩
      simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at ht
      cases t
      · rfl
      · change MultiDom.a₀ = MultiDom.b₀ ∨ MultiDom.a₀ = MultiDom.b₁ ∨
          MultiDom.a₀ = MultiDom.b₂ at ht
        rcases ht with h | h | h <;> cases h
    · refine ⟨false, by
        simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inr rfl,
        fun t ht ↦ ?_⟩
      simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at ht
      cases t
      · rfl
      · change MultiDom.a₁ = MultiDom.b₀ ∨ MultiDom.a₁ = MultiDom.b₁ ∨
          MultiDom.a₁ = MultiDom.b₂ at ht
        rcases ht with h | h | h <;> cases h
    · refine ⟨true, by
        simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inl rfl,
        fun t ht ↦ ?_⟩
      simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at ht
      cases t
      · change MultiDom.b₀ = MultiDom.a₀ ∨ MultiDom.b₀ = MultiDom.a₁ at ht
        rcases ht with h | h <;> cases h
      · rfl
    · refine ⟨true, by
        simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inr (Or.inl rfl),
        fun t ht ↦ ?_⟩
      simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at ht
      cases t
      · change MultiDom.b₁ = MultiDom.a₀ ∨ MultiDom.b₁ = MultiDom.a₁ at ht
        rcases ht with h | h <;> cases h
      · rfl
    · refine ⟨true, by
        simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig]; exact Or.inr (Or.inr rfl),
        fun t ht ↦ ?_⟩
      simp only [TypeSignature.mem_typeInterp_iff, multiTypeSig] at ht
      cases t
      · change MultiDom.b₂ = MultiDom.a₀ ∨ MultiDom.b₂ = MultiDom.a₁ at ht
        rcases ht with h | h <;> cases h
      · rfl
  refine ⟨htyped, multi_width, ?_⟩
  let varT : Fin 2 → Bool := fun i ↦ i = 1
  let xs : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  let γ : multiL0.Formula (Fin 2) :=
    Relations.formula (L := multiL0) (n := 2) () ![Term.var 0, Term.var 1]
  let ψbody : multiL1.Formula (Fin 2) :=
    Relations.formula (L := multiL1) (n := 2) () ![Term.var 0, Term.var 1]
  have hbv : RepresentsSatSet multiEnc
      (satSet multiTypeSig varT MultiDom γ xs (multiLayout_covers _)) (0b011001#6) := by
    rw [representsSatSet_iff]
    refine ⟨satSet_subset_tupleDomain _ _ _ _ _ _, fun k ↦ ?_⟩
    obtain ⟨d, rfl⟩ := multiEnc.surjective k
    simp only [Equiv.symm_apply_apply]
    have hρ : ∀ i : Fin 2, d.1 (xs i) = d.1 i := fun _ ↦ rfl
    have hmem : d.1 ∈ satSet multiTypeSig varT MultiDom γ xs (multiLayout_covers _) ↔
        ((d.1 0 = MultiDom.a₀ ∧ (d.1 1 = MultiDom.b₀ ∨ d.1 1 = MultiDom.b₂)) ∨
          (d.1 0 = MultiDom.a₁ ∧ d.1 1 = MultiDom.b₁)) := by
      rw [mem_satSet_iff, realize_restrictToLayout_iff γ xs (multiLayout_covers _) (ρ := d.1) hρ]
      dsimp only [xs]
      rw [and_iff_right d.2]
      rfl
    rw [hmem, ← BitVec.getLsbD_eq_getElem]
    have hd0 : d.1 0 ∈ multiTypeSig.typeInterp MultiDom false :=
      (mem_tupleDomain_iff.mp d.2) 0
    have hd1 : d.1 1 ∈ multiTypeSig.typeInterp MultiDom true :=
      (mem_tupleDomain_iff.mp d.2) 1
    have hval : (multiEnc d : ℕ) =
        ((multiOrd.enum false).symm ⟨d.1 0, hd0⟩ : ℕ) +
        ((multiOrd.enum true).symm ⟨d.1 1, hd1⟩ : ℕ) * 2 := by
      rw [multiEnc, Equiv.trans_apply, TypeOrdering.tupleDomainEquiv_apply]
      change (finPiFinEquiv (multiOrd.coordsEquiv varT xs d) : ℕ) = _
      rw [finPiFinEquiv_apply, Fin.sum_univ_two]
      have hp0 : (∏ j : Fin (0 : Fin 2).val,
          multiOrd.size (varT (xs (Fin.castLE (0 : Fin 2).is_lt.le j)))) = 1 :=
        Fin.prod_univ_zero _
      have hp1 : (∏ j : Fin (1 : Fin 2).val,
          multiOrd.size (varT (xs (Fin.castLE (1 : Fin 2).is_lt.le j)))) = 2 := by
        simp [varT, xs, multiOrd]
      simp only [TypeOrdering.coordsEquiv_apply, hp0, hp1, mul_one]
      rfl
    rw [hval, multiOrd_enum_false_symm_val, multiOrd_enum_true_symm_val]
    have hd0' : d.1 0 = MultiDom.a₀ ∨ d.1 0 = MultiDom.a₁ :=
      (TypeSignature.mem_typeInterp_iff _).mp hd0
    have hd1' : d.1 1 = MultiDom.b₀ ∨ d.1 1 = MultiDom.b₁ ∨ d.1 1 = MultiDom.b₂ :=
      (TypeSignature.mem_typeInterp_iff _).mp hd1
    rcases hd0' with h0 | h0 <;> rcases hd1' with h1 | h1 | h1 <;>
      simp only [h0, h1] <;> decide
  refine ⟨0b011001#6, groundForallBv multiEnc (0b011001#6) ψbody (multiLayout_covers _),
    hbv, by decide, by decide,
    isGroundingFor_groundForallBv multiEnc γ (multiLayout_covers _) ψbody
      (multiLayout_covers _) hbv,
    ?_, ?_⟩
  · let S₁ : multiL1.Structure MultiDom :=
      { funMap := fun {_} f ↦ Empty.elim f, RelMap := fun _ _ ↦ True }
    refine ⟨S₁, ?_⟩
    rw [realize_groundForallBv]
    intro d _
    have hρ : ∀ i : Fin 2, d ((Function.Embedding.refl (Fin 2)) i) = d i := fun _ ↦ rfl
    rw [realize_restrictToLayout_iff ψbody (Function.Embedding.refl (Fin 2))
      (multiLayout_covers _) (ρ := d) hρ]
    simp only [ψbody]
    trivial
  · let S₁ : multiL1.Structure MultiDom :=
      { funMap := fun {_} f ↦ Empty.elim f, RelMap := fun _ _ ↦ False }
    refine ⟨S₁, ?_⟩
    rw [realize_groundForallBv]
    intro h
    have ha : ![MultiDom.a₀, MultiDom.b₀] ∈
        satSet multiTypeSig varT MultiDom γ xs (multiLayout_covers _) := by
      have hρ : ∀ i : Fin 2, (![MultiDom.a₀, MultiDom.b₀]) (xs i) =
          (![MultiDom.a₀, MultiDom.b₀]) i := fun _ ↦ rfl
      rw [mem_satSet_iff, realize_restrictToLayout_iff γ xs (multiLayout_covers _)
        (ρ := ![MultiDom.a₀, MultiDom.b₀]) hρ, mem_tupleDomain_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simp only [TypeSignature.mem_typeInterp_iff, varT, xs, multiTypeSig]
          exact Or.inl rfl
        · simp only [TypeSignature.mem_typeInterp_iff, varT, xs, multiTypeSig]
          exact Or.inl rfl
      · simp only [γ]
        exact Or.inl ⟨rfl, Or.inl rfl⟩
    have hact := (mem_activeTuples_iff_of_represents hbv ![MultiDom.a₀, MultiDom.b₀]).mpr ha
    have hfalse := h ![MultiDom.a₀, MultiDom.b₀] hact
    have hρ : ∀ i : Fin 2, (![MultiDom.a₀, MultiDom.b₀]) ((Function.Embedding.refl (Fin 2)) i) =
        (![MultiDom.a₀, MultiDom.b₀]) i := fun _ ↦ rfl
    rw [realize_restrictToLayout_iff ψbody (Function.Embedding.refl (Fin 2))
      (multiLayout_covers _) (ρ := ![MultiDom.a₀, MultiDom.b₀]) hρ] at hfalse
    simp only [ψbody] at hfalse
    exact hfalse

end MultiTypeWitness

end Papers.arxiv_2408_07980

end
