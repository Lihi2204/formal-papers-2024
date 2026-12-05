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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Typed First-Order Logic, Variable Layouts, and Model Expansion

Formalizes Section 2 (`Preliminaries`, `main.tex:120-154`) of Van Laer, Vandevelde, and Vennekens,
"Efficiently grounding FOL using bit vectors" (`arXiv:2408.07980`), built directly on Mathlib's
`FirstOrder.Language`, `FirstOrder.Language.Structure`, `FirstOrder.Language.Formula`, and
`FirstOrder.Language.withConstants`.

## Main definitions

- `Papers.arxiv_2408_07980.TypeSignature`: designated unary type predicates $\tau_1, \dots,
  \tau_k$ in a first-order vocabulary `L`.
- `Papers.arxiv_2408_07980.IsTypedStructure`: condition that the type interpretations partition
  the domain $D$ (`main.tex:134`).
- `Papers.arxiv_2408_07980.LayoutCovers`: condition that a variable tuple
  $\vec{x} : \mathrm{Fin}\ n \hookrightarrow V$ contains all free variables of $\phi$
  (`main.tex:158`).
- `Papers.arxiv_2408_07980.tupleDomain` and `Papers.arxiv_2408_07980.tupleFinset`:
  the Cartesian product $\tau_{x_1}^S \times \dots \times \tau_{x_n}^S$.
- `Papers.arxiv_2408_07980.typedAll`, `Papers.arxiv_2408_07980.typedEx`,
  `Papers.arxiv_2408_07980.typedAlls`, `Papers.arxiv_2408_07980.typedExs`:
  typed universal and existential quantifiers relativized to $\tau_x$.
- `Papers.arxiv_2408_07980.restrictToLayout`: canonical restriction of a formula $\phi$ with
  free variables in $\vec{x}$ to an `L.Formula (Fin n)`.
- `Papers.arxiv_2408_07980.modelExpansions` and `Papers.arxiv_2408_07980.IsGroundingFor`:
  Model Expansion $MX(\phi, S_0)$ and semantic grounding equivalence (`main.tex:138-153`).

## Main results

- `Papers.arxiv_2408_07980.IsTypedStructure.pairwise_disjoint_typeInterp`,
  `Papers.arxiv_2408_07980.IsTypedStructure.iUnion_typeInterp`, and
  `Papers.arxiv_2408_07980.IsTypedStructure.card_domain_eq_sum`:
  partition and cardinality laws for typed structures.
- `Papers.arxiv_2408_07980.card_tupleFinset` and `Papers.arxiv_2408_07980.card_tupleFinset_le`:
  product size $\prod_i |\tau_{x_i}^S|$ and the $k^n$ bound (`main.tex:188`, `main.tex:367`).
- `Papers.arxiv_2408_07980.realize_typedAll`, `Papers.arxiv_2408_07980.realize_typedEx`,
  `Papers.arxiv_2408_07980.realize_typedAlls`, `Papers.arxiv_2408_07980.realize_typedExs`:
  exact semantics of typed quantifiers.
-/

public section

namespace Papers.arxiv_2408_07980

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w u' u''

/-! ### Typed vocabularies and typed structures -/

/-- Designated unary type predicates $\tau_j$ in a first-order language `L` (`main.tex:134`). -/
@[ext]
structure TypeSignature (L : Language.{u, v}) (ι : Type u'') where
  /-- The unary predicate symbol interpreting each type index. -/
  typePred : ι → L.Relations 1

namespace TypeSignature

variable {L : Language.{u, v}} {ι : Type u''}

/-- The interpretation $\tau_t^S \subseteq D$ of type `t` in structure `S` (`main.tex:134`). -/
def typeInterp (T : TypeSignature L ι) (D : Type w) [L.Structure D] (t : ι) : Set D :=
  { d : D | RelMap (T.typePred t) ![d] }

/-- Membership characterization for `typeInterp`. -/
@[simp]
theorem mem_typeInterp_iff (T : TypeSignature L ι) {D : Type w} [L.Structure D] {t : ι} {d : D} :
    d ∈ T.typeInterp D t ↔ RelMap (T.typePred t) ![d] := by
  rfl

/-- Pull back a `TypeSignature` along a language homomorphism `L →ᴸ L'`. -/
def map (T : TypeSignature L ι) {L' : Language} (φ : L →ᴸ L') : TypeSignature L' ι where
  typePred t := φ.onRelation (T.typePred t)

/-- Evaluation of `TypeSignature.map` on a type index. -/
@[simp]
theorem map_typePred (T : TypeSignature L ι) {L' : Language} (φ : L →ᴸ L') (t : ι) :
    (T.map φ).typePred t = φ.onRelation (T.typePred t) := by
  rfl

/-- Mapping a type signature along an expansion preserves type interpretations. -/
@[simp]
theorem typeInterp_map (T : TypeSignature L ι) {L' : Language} (φ : L →ᴸ L')
    (D : Type w) [S : L.Structure D] {S' : L'.Structure D}
    [@LHom.IsExpansionOn L L' φ D S S'] (t : ι) :
    @TypeSignature.typeInterp L' ι (T.map φ) D S' t = T.typeInterp D t := by
  let _ : L'.Structure D := S'
  ext d
  simp [TypeSignature.typeInterp, map_typePred]

/-- Finite set interpretation of type `t` in a finite structure `D`. -/
def typeFinset (T : TypeSignature L ι) (D : Type w) [L.Structure D] [Fintype D]
    (t : ι) [DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])] : Finset D :=
  Finset.univ.filter (fun d : D ↦ RelMap (T.typePred t) ![d])

/-- Membership characterization for `typeFinset`. -/
@[simp]
theorem mem_typeFinset_iff (T : TypeSignature L ι) {D : Type w} [L.Structure D] [Fintype D]
    {t : ι} [DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])] {d : D} :
    d ∈ T.typeFinset D t ↔ d ∈ T.typeInterp D t := by
  simp [typeFinset, typeInterp]

/-- Coercion of `typeFinset` to `Set D` equals `typeInterp`. -/
@[simp]
theorem coe_typeFinset (T : TypeSignature L ι) (D : Type w) [L.Structure D] [Fintype D]
    (t : ι) [DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])] :
    (T.typeFinset D t : Set D) = T.typeInterp D t := by
  ext d
  simp

end TypeSignature

/-- A structure `S` on domain `D` is a *typed structure* for `T` if the type interpretations
$\tau_t^S$ partition `D`, i.e. every domain element belongs to a unique type (`main.tex:134`). -/
def IsTypedStructure {L : Language.{u, v}} {ι : Type u''}
    (T : TypeSignature L ι) (D : Type w) [L.Structure D] : Prop :=
  ∀ d : D, ∃! t : ι, d ∈ T.typeInterp D t

namespace IsTypedStructure

variable {L : Language.{u, v}} {ι : Type u''} {T : TypeSignature L ι}
variable {D : Type w} [L.Structure D]

/-- Characterization of `IsTypedStructure`. -/
theorem iff_existsUnique :
    IsTypedStructure T D ↔ ∀ d : D, ∃! t : ι, d ∈ T.typeInterp D t := by
  rfl

/-- In a typed structure, distinct types have disjoint interpretations. -/
theorem pairwise_disjoint_typeInterp (hT : IsTypedStructure T D) :
    Pairwise fun t₁ t₂ : ι ↦ Disjoint (T.typeInterp D t₁) (T.typeInterp D t₂) := by
  intro t₁ t₂ hne
  rw [Set.disjoint_left]
  intro d hd₁ hd₂
  exact hne ((hT d).unique hd₁ hd₂)

/-- In a typed structure, the union of all type interpretations is the full domain `D`. -/
theorem iUnion_typeInterp (hT : IsTypedStructure T D) :
    (⋃ t : ι, T.typeInterp D t) = Set.univ := by
  ext d
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (hT d).exists

/-- In a typed structure, every element has a unique type, giving a canonical equivalence
`D ≃ Σ t : ι, T.typeInterp D t`. -/
noncomputable def domainEquivSigma (hT : IsTypedStructure T D) :
    D ≃ Σ t : ι, T.typeInterp D t where
  toFun d := ⟨(hT d).choose, ⟨d, (hT d).choose_spec.1⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨t, ⟨d, hd⟩⟩
    have ht : (hT d).choose = t := ((hT d).choose_spec.2 t hd).symm
    cases ht
    rfl

/-- In a finite typed structure over finitely many types, $|D| = \sum_t |\tau_t^S|$. -/
theorem card_domain_eq_sum (hT : IsTypedStructure T D) [Fintype D] [Fintype ι]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])] :
    Fintype.card D = ∑ t : ι, (T.typeFinset D t).card := by
  classical
  have hcard : Fintype.card D = Fintype.card (Σ t : ι, T.typeInterp D t) :=
    Fintype.card_congr hT.domainEquivSigma
  rw [hcard, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.card_of_subtype (T.typeFinset D t) (fun _ ↦ T.mem_typeFinset_iff)]

end IsTypedStructure

/-! ### Variable layouts and Cartesian tuple domains -/

/-- A variable tuple `xs : Fin n ↪ V` *covers* `φ` if every free variable of `φ` occurs in `xs`
(`main.tex:158`). -/
@[expose]
def LayoutCovers {L : Language.{u, v}} {V : Type u'} [DecidableEq V] {n : ℕ}
    (φ : L.Formula V) (xs : Fin n ↪ V) : Prop :=
  ∀ v ∈ φ.freeVarFinset, v ∈ Set.range xs

/-- A variable tuple `xs : Fin n ↪ V` *covers* a term `t` if every variable of `t` occurs in
`xs`. -/
@[expose]
def TermLayoutCovers {L : Language.{u, v}} {V : Type u'} [DecidableEq V] {n : ℕ}
    (t : L.Term V) (xs : Fin n ↪ V) : Prop :=
  ∀ v ∈ t.varFinset, v ∈ Set.range xs

/-- The Cartesian product $\tau_{x_1}^S \times \dots \times \tau_{x_n}^S \subseteq D^n$ of the
type interpretations for a layout `xs` (`main.tex:161`). -/
def tupleDomain {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D]
    {n : ℕ} (xs : Fin n ↪ V) : Set (Fin n → D) :=
  { d : Fin n → D | ∀ i : Fin n, d i ∈ T.typeInterp D (varType (xs i)) }

/-- Membership characterization for `tupleDomain`. -/
theorem mem_tupleDomain_iff {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    {T : TypeSignature L ι} {varType : V → ι} {D : Type w} [L.Structure D]
    {n : ℕ} {xs : Fin n ↪ V} {d : Fin n → D} :
    d ∈ tupleDomain T varType D xs ↔ ∀ i : Fin n, d i ∈ T.typeInterp D (varType (xs i)) := by
  rfl

/-- Finite Cartesian product `Finset` of $\tau_{x_1}^S \times \dots \times \tau_{x_n}^S$. -/
def tupleFinset {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D] [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} (xs : Fin n ↪ V) : Finset (Fin n → D) :=
  Fintype.piFinset fun i : Fin n ↦ T.typeFinset D (varType (xs i))

/-- Membership characterization for `tupleFinset`. -/
@[simp]
theorem mem_tupleFinset_iff {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D] [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} {xs : Fin n ↪ V} {d : Fin n → D} :
    d ∈ tupleFinset T varType D xs ↔ d ∈ tupleDomain T varType D xs := by
  simp [tupleFinset, Fintype.mem_piFinset, tupleDomain]

/-- Coercion of `tupleFinset` to `Set (Fin n → D)` equals `tupleDomain`. -/
@[simp]
theorem coe_tupleFinset {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D] [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} (xs : Fin n ↪ V) :
    (tupleFinset T varType D xs : Set (Fin n → D)) = tupleDomain T varType D xs := by
  ext d
  simp

/-- The size of the tuple domain equals $\prod_{i=1}^n |\tau_{x_i}^S|$ (`main.tex:367`). -/
theorem card_tupleFinset {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D] [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} (xs : Fin n ↪ V) :
    (tupleFinset T varType D xs).card = ∏ i : Fin n, (T.typeFinset D (varType (xs i))).card := by
  simp [tupleFinset, Fintype.card_piFinset]

/-- Upper bound $|\prod_{i=1}^n \tau_{x_i}^S| \le k^n$ when $|\tau_{x_i}^S| \le k$ for all $i$
(`main.tex:188`). -/
theorem card_tupleFinset_le {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
    (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D] [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n k : ℕ} (xs : Fin n ↪ V) (hk : ∀ i : Fin n, (T.typeFinset D (varType (xs i))).card ≤ k) :
    (tupleFinset T varType D xs).card ≤ k ^ n := by
  rw [card_tupleFinset]
  calc
    ∏ i : Fin n, (T.typeFinset D (varType (xs i))).card ≤ ∏ _i : Fin n, k :=
      Finset.prod_le_prod fun i _ ↦ hk i
    _ = k ^ n := by simp

/-! ### Layout operations: insertion, swap, and removal -/

/-- Insert a fresh variable `y ∉ range xs` into layout `xs : Fin n ↪ V` at position
`i : Fin (n + 1)` (`main.tex:237`, generalized from `1..n` to `Fin (n + 1)`). -/
def insertLayout {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (i : Fin (n + 1))
    (y : V) (hy : y ∉ Set.range xs) : Fin (n + 1) ↪ V where
  toFun := Fin.insertNth i y xs
  inj' := by
    intro a b hab
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = a
      · exact hb.symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact (hy ⟨k, hab.symm⟩).elim
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
      by_cases hb : b = i
      · subst hb
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact (hy ⟨k, hab⟩).elim
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [Fin.insertNth_apply_succAbove] at hab
        exact congrArg i.succAbove (xs.injective hab)

/-- Value of `insertLayout` at the insertion position `i`. -/
@[simp]
theorem insertLayout_apply_same {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (i : Fin (n + 1))
    (y : V) (hy : y ∉ Set.range xs) :
    insertLayout xs i y hy i = y := by
  exact Fin.insertNth_apply_same (α := fun _ ↦ V) i y xs

/-- Value of `insertLayout` at `i.succAbove k`. -/
@[simp]
theorem insertLayout_apply_succAbove {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (i : Fin (n + 1))
    (y : V) (hy : y ∉ Set.range xs) (k : Fin n) :
    insertLayout xs i y hy (i.succAbove k) = xs k := by
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ V) i y xs k

/-- Swap positions `i` and `j` in a layout `xs : Fin n ↪ V` (`main.tex:244`). -/
def swapLayout {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (i j : Fin n) : Fin n ↪ V :=
  (Equiv.swap i j).toEmbedding.trans xs

/-- Evaluation of `swapLayout`. -/
@[simp]
theorem swapLayout_apply {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (i j k : Fin n) :
    swapLayout xs i j k = xs (Equiv.swap i j k) := by
  rfl

/-- Remove position `i` from a layout `xs : Fin (n + 1) ↪ V` (`main.tex:257`). -/
def removeLayout {V : Type u'} {n : ℕ} (xs : Fin (n + 1) ↪ V) (i : Fin (n + 1)) : Fin n ↪ V :=
  (Fin.succAboveEmb i).trans xs

/-- Evaluation of `removeLayout`. -/
@[simp]
theorem removeLayout_apply {V : Type u'} {n : ℕ} (xs : Fin (n + 1) ↪ V) (i : Fin (n + 1))
    (k : Fin n) :
    removeLayout xs i k = xs (i.succAbove k) := by
  rfl

/-- Permute a layout `xs : Fin n ↪ V` along any permutation `σ : Equiv.Perm (Fin n)`. -/
def permLayout {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (σ : Equiv.Perm (Fin n)) : Fin n ↪ V :=
  σ.toEmbedding.trans xs

/-- Evaluation of `permLayout`. -/
@[simp]
theorem permLayout_apply {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    permLayout xs σ k = xs (σ k) := by
  rfl

/-- `swapLayout` is `permLayout` for the transposition `Equiv.swap i j`. -/
theorem swapLayout_eq_permLayout {V : Type u'} {n : ℕ} (xs : Fin n ↪ V) (i j : Fin n) :
    swapLayout xs i j = permLayout xs (Equiv.swap i j) := by
  rfl

/-! ### Restricting terms and formulas to a covering layout -/

section RestrictToLayout

variable {L : Language.{u, v}} {V : Type u'} [DecidableEq V]

/-- Every variable in `Term.varFinset t` equals `t.varFinsetLeft` after `Term.relabel Sum.inl`. -/
theorem varFinsetLeft_relabel_inl (t : L.Term V) :
    (t.relabel (Sum.inl : V → V ⊕ Fin 0)).varFinsetLeft = t.varFinset := by
  induction t with
  | var v => rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset]
    exact Finset.biUnion_congr rfl fun i _ ↦ ih i

/-- `LayoutCovers` for conjunctions splits into both conjuncts. -/
theorem layoutCovers_inf_iff {n : ℕ} {φ ψ : L.Formula V} {xs : Fin n ↪ V} :
    LayoutCovers (φ ⊓ ψ) xs ↔ LayoutCovers φ xs ∧ LayoutCovers ψ xs := by
  simp only [LayoutCovers, Min.min, BoundedFormula.not, BoundedFormula.freeVarFinset,
    Finset.union_empty, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩
  · rintro ⟨hφ, hψ⟩ v (hv | hv)
    · exact hφ v hv
    · exact hψ v hv

/-- `LayoutCovers` for disjunctions splits into both disjuncts. -/
theorem layoutCovers_sup_iff {n : ℕ} {φ ψ : L.Formula V} {xs : Fin n ↪ V} :
    LayoutCovers (φ ⊔ ψ) xs ↔ LayoutCovers φ xs ∧ LayoutCovers ψ xs := by
  have hfv : (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
    change (φ.not.imp ψ).freeVarFinset = _
    simp
  simp only [LayoutCovers, hfv, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩
  · rintro ⟨hφ, hψ⟩ v (hv | hv)
    · exact hφ v hv
    · exact hψ v hv

/-- `LayoutCovers` for negation is equivalent to `LayoutCovers` of the subformula. -/
theorem layoutCovers_not_iff {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V} :
    LayoutCovers φ.not xs ↔ LayoutCovers φ xs := by
  change (∀ v ∈ (φ.imp ⊥).freeVarFinset, v ∈ Set.range xs) ↔ _
  simp [LayoutCovers]

/-- `LayoutCovers` for implication splits into antecedent and consequent. -/
theorem layoutCovers_imp_iff {n : ℕ} {φ ψ : L.Formula V} {xs : Fin n ↪ V} :
    LayoutCovers (φ.imp ψ) xs ↔ LayoutCovers φ xs ∧ LayoutCovers ψ xs := by
  simp only [LayoutCovers, BoundedFormula.freeVarFinset, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩
  · rintro ⟨hφ, hψ⟩ v (hv | hv)
    · exact hφ v hv
    · exact hψ v hv

/-- `LayoutCovers` for a relational atom splits across all argument terms. -/
theorem layoutCovers_rel_iff {n m : ℕ} {R : L.Relations m} {ts : Fin m → L.Term V}
    {xs : Fin n ↪ V} :
    LayoutCovers (R.formula ts) xs ↔ ∀ j : Fin m, TermLayoutCovers (ts j) xs := by
  simp only [LayoutCovers, TermLayoutCovers, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    varFinsetLeft_relabel_inl]
  constructor
  · intro h j v hv
    exact h v ⟨j, hv⟩
  · rintro h v ⟨j, hv⟩
    exact h j v hv

/-- `LayoutCovers` for an equality atom splits across both terms. -/
theorem layoutCovers_equal_iff {n : ℕ} {t₁ t₂ : L.Term V} {xs : Fin n ↪ V} :
    LayoutCovers (t₁.equal t₂) xs ↔ TermLayoutCovers t₁ xs ∧ TermLayoutCovers t₂ xs := by
  simp only [LayoutCovers, TermLayoutCovers, Term.equal, Term.bdEqual,
    BoundedFormula.freeVarFinset, Finset.mem_union, varFinsetLeft_relabel_inl]
  constructor
  · intro h
    exact ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩
  · rintro ⟨h₁, h₂⟩ v (hv | hv)
    · exact h₁ v hv
    · exact h₂ v hv

/-- `LayoutCovers` is preserved under inserting a fresh variable. -/
theorem LayoutCovers.insertLayout {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V}
    (hfree : LayoutCovers φ xs) (i : Fin (n + 1)) (y : V) (hy : y ∉ Set.range xs) :
    LayoutCovers φ (Papers.arxiv_2408_07980.insertLayout xs i y hy) := by
  intro v hv
  obtain ⟨k, rfl⟩ := hfree v hv
  exact ⟨i.succAbove k, insertLayout_apply_succAbove xs i y hy k⟩

/-- `LayoutCovers` is preserved under swapping two layout positions. -/
theorem LayoutCovers.swapLayout {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V}
    (hfree : LayoutCovers φ xs) (i j : Fin n) :
    LayoutCovers φ (Papers.arxiv_2408_07980.swapLayout xs i j) := by
  intro v hv
  obtain ⟨k, rfl⟩ := hfree v hv
  exact ⟨Equiv.swap i j k, by simp⟩

/-- `LayoutCovers` is preserved under any permutation of layout positions. -/
theorem LayoutCovers.permLayout {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V}
    (hfree : LayoutCovers φ xs) (σ : Equiv.Perm (Fin n)) :
    LayoutCovers φ (Papers.arxiv_2408_07980.permLayout xs σ) := by
  intro v hv
  obtain ⟨k, rfl⟩ := hfree v hv
  exact ⟨σ.symm k, by simp⟩

/-- Computable unique index lookup of a variable `v ∈ Set.range xs` in a layout `xs : Fin n ↪ V`. -/
def layoutIndex {n : ℕ} (xs : Fin n ↪ V) (v : V) (hv : v ∈ Set.range xs) : Fin n :=
  Fin.find (fun i : Fin n ↦ xs i = v) hv

/-- Specification of `layoutIndex`: applying `xs` recovers `v`. -/
@[simp]
theorem layoutIndex_spec {n : ℕ} (xs : Fin n ↪ V) {v : V} (hv : v ∈ Set.range xs) :
    xs (layoutIndex xs v hv) = v :=
  Fin.find_spec (p := fun i : Fin n ↦ xs i = v) hv

/-- `layoutIndex` of `xs i` is `i`. -/
@[simp]
theorem layoutIndex_apply {n : ℕ} (xs : Fin n ↪ V) (i : Fin n) :
    layoutIndex xs (xs i) ⟨i, rfl⟩ = i :=
  xs.injective (layoutIndex_spec xs ⟨i, rfl⟩)

/-- Canonical restriction of a term `t` covered by layout `xs : Fin n ↪ V` to `L.Term (Fin n)`. -/
def restrictTermToLayout {n : ℕ} (t : L.Term V) (xs : Fin n ↪ V) (ht : TermLayoutCovers t xs) :
    L.Term (Fin n) :=
  t.restrictVar fun v ↦ layoutIndex xs v.1 (ht v.1 v.2)

/-- Evaluating `restrictTermToLayout t xs ht` at `d : Fin n → D` agrees with evaluating `t` at any
valuation `ρ : V → D` extending `d` along `xs`. -/
theorem realize_restrictTermToLayout_eq {D : Type w} [L.Structure D] {n : ℕ}
    (t : L.Term V) (xs : Fin n ↪ V) (ht : TermLayoutCovers t xs)
    {d : Fin n → D} {ρ : V → D} (hρ : ∀ i : Fin n, ρ (xs i) = d i) :
    (restrictTermToLayout t xs ht).realize d = t.realize ρ := by
  refine Term.realize_restrictVar ρ fun a ↦ ?_
  rw [← hρ, layoutIndex_spec]

/-- Canonical evaluation of a term covered by layout `xs` at a tuple `d : Fin n → D`. -/
def evalTerm {D : Type w} [L.Structure D] {n : ℕ}
    (t : L.Term V) (xs : Fin n ↪ V) (ht : TermLayoutCovers t xs) (d : Fin n → D) : D :=
  (restrictTermToLayout t xs ht).realize d

/-- `evalTerm` on a layout variable `xs i` returns `d i`. -/
@[simp]
theorem evalTerm_var {D : Type w} [L.Structure D] {n : ℕ}
    (xs : Fin n ↪ V) (i : Fin n) (d : Fin n → D) :
    evalTerm (L := L) (Term.var (xs i)) xs (fun v hv ↦ by
      simp only [Term.varFinset, Finset.mem_singleton] at hv
      exact ⟨i, hv.symm⟩) d = d i := by
  simp [evalTerm, restrictTermToLayout, Term.restrictVar]

/-- `evalTerm` commutes with function application. -/
theorem evalTerm_func {D : Type w} [L.Structure D] {n m : ℕ}
    (f : L.Functions m) (ts : Fin m → L.Term V) (xs : Fin n ↪ V)
    (hft : TermLayoutCovers (Term.func f ts) xs) (d : Fin n → D) :
    evalTerm (Term.func f ts) xs hft d =
      funMap f fun j ↦ evalTerm (ts j) xs
        (fun v hv ↦ hft v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)) d := by
  have hstep : ∀ (t : L.Term V) (f₁ f₂ : t.varFinset → Fin n),
      (∀ a, f₁ a = f₂ a) → (t.restrictVar f₁).realize d = (t.restrictVar f₂).realize d := by
    intro t f₁ f₂ h
    have : f₁ = f₂ := funext h
    rw [this]
  simp only [evalTerm, restrictTermToLayout, Term.restrictVar, Term.realize_func]
  exact congrArg (funMap f) (funext fun j ↦ hstep (ts j) _ _ fun a ↦ xs.injective (by simp))

/-- Canonical restriction of a formula `φ` covered by layout `xs : Fin n ↪ V` to
`L.Formula (Fin n)`. Works uniformly even when the structure domain `D` is empty. -/
def restrictToLayout {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) :
    L.Formula (Fin n) :=
  φ.restrictFreeVar fun v ↦ layoutIndex xs v.1 (hfree v.1 v.2)

/-- Realizing `restrictToLayout φ xs hfree` at `d` agrees with `φ.Realize ρ` for every valuation
`ρ : V → D` extending `d` along `xs`. -/
theorem realize_restrictToLayout_iff {D : Type w} [L.Structure D] {n : ℕ}
    (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs)
    {d : Fin n → D} {ρ : V → D} (hρ : ∀ i : Fin n, ρ (xs i) = d i) :
    (restrictToLayout φ xs hfree).Realize d ↔ φ.Realize ρ := by
  refine BoundedFormula.realize_restrictFreeVar ρ fun a ↦ ?_
  rw [← hρ, layoutIndex_spec]

/-- On an empty domain, any two `restrictFreeVar` images of the same bounded formula realize
identically. -/
private theorem realize_restrictFreeVar_of_isEmpty {D : Type w} [L.Structure D] [hD : IsEmpty D]
    {β γ : Type*} {l : ℕ} (φ : L.BoundedFormula V l)
    (f : φ.freeVarFinset → β) (g : φ.freeVarFinset → γ)
    (v₁ : β → D) (v₂ : γ → D) (xs : Fin l → D) :
    (φ.restrictFreeVar f).Realize v₁ xs ↔ (φ.restrictFreeVar g).Realize v₂ xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ _ =>
    simp only [BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    exact hD.elim ((t₁.restrictVarLeft _).realize (Sum.elim v₁ xs))
  | rel R ts =>
    simp only [BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    suffices ∀ a b : Fin _ → D, RelMap R a ↔ RelMap R b from this _ _
    intro a b
    have hab : a = b := funext fun i ↦ hD.elim (a i)
    rw [hab]
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    rw [ih₁ _ _ xs, ih₂ _ _ xs]
  | all _ _ =>
    simp only [BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    exact ⟨fun _ a ↦ hD.elim a, fun _ a ↦ hD.elim a⟩

/-- Two `restrictFreeVar` images of the same formula realize identically whenever their target
assignments agree on `φ.freeVarFinset`. -/
private theorem realize_restrictFreeVar_congr {D : Type w} [L.Structure D] {β γ : Type*}
    {l : ℕ} (φ : L.BoundedFormula V l) {f : φ.freeVarFinset → β} {g : φ.freeVarFinset → γ}
    {v₁ : β → D} {v₂ : γ → D} {xs : Fin l → D} (hfg : ∀ a, v₁ (f a) = v₂ (g a)) :
    (φ.restrictFreeVar f).Realize v₁ xs ↔ (φ.restrictFreeVar g).Realize v₂ xs := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    let ρ : V → D := fun v ↦ if hv : v ∈ φ.freeVarFinset then v₁ (f ⟨v, hv⟩) else d₀
    have h₁ : (φ.restrictFreeVar f).Realize v₁ xs ↔ φ.Realize ρ xs :=
      BoundedFormula.realize_restrictFreeVar ρ fun a ↦ by simp [ρ, a.2]
    have h₂ : (φ.restrictFreeVar g).Realize v₂ xs ↔ φ.Realize ρ xs :=
      BoundedFormula.realize_restrictFreeVar ρ fun a ↦ by simp [ρ, a.2, hfg a]
    exact h₁.trans h₂.symm
  · have : IsEmpty D := not_nonempty_iff.mp hD
    exact realize_restrictFreeVar_of_isEmpty φ f g v₁ v₂ xs

/-- Realizing `restrictToLayout` is proof-irrelevant and invariant under layout relabeling. -/
theorem realize_restrictToLayout_relabel {D : Type w} [L.Structure D] {n m : ℕ}
    (φ : L.Formula V) {xs : Fin n ↪ V} {ys : Fin m ↪ V}
    (hxs : LayoutCovers φ xs) (hys : LayoutCovers φ ys)
    {dx : Fin n → D} {dy : Fin m → D}
    (hagree : ∀ v (hv : v ∈ φ.freeVarFinset),
      dx (layoutIndex xs v (hxs v hv)) = dy (layoutIndex ys v (hys v hv))) :
    (restrictToLayout φ xs hxs).Realize dx ↔ (restrictToLayout φ ys hys).Realize dy :=
  realize_restrictFreeVar_congr φ fun a ↦ hagree a.1 a.2

/-- Helper: realize `restrictToLayout φ xs hfree` via an arbitrary element `e : D`. -/
private theorem realize_restrictToLayout_of_elem {D : Type w} [L.Structure D] {n : ℕ}
    (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs)
    (d : Fin n → D) (e : D) :
    (restrictToLayout φ xs hfree).Realize d ↔
      φ.Realize (fun v ↦ if hv : v ∈ Set.range xs then d (layoutIndex xs v hv) else e) := by
  refine realize_restrictToLayout_iff φ xs hfree fun k ↦ ?_
  have hk : xs k ∈ Set.range xs := ⟨k, rfl⟩
  simp [hk]

/-- Realizing `restrictToLayout` on `⊥` is always `False`. -/
@[simp]
theorem realize_restrictToLayout_bot {D : Type w} [L.Structure D] {n : ℕ}
    (xs : Fin n ↪ V) (h : LayoutCovers (⊥ : L.Formula V) xs) (d : Fin n → D) :
    (restrictToLayout (⊥ : L.Formula V) xs h).Realize d ↔ False := by
  simp [restrictToLayout, Formula.Realize, BoundedFormula.restrictFreeVar, BoundedFormula.Realize]

/-- Realizing `restrictToLayout` on `⊤` is always `True`. -/
@[simp]
theorem realize_restrictToLayout_top {D : Type w} [L.Structure D] {n : ℕ}
    (xs : Fin n ↪ V) (h : LayoutCovers (⊤ : L.Formula V) xs) (d : Fin n → D) :
    (restrictToLayout (⊤ : L.Formula V) xs h).Realize d ↔ True := by
  simp [restrictToLayout, Formula.Realize, BoundedFormula.restrictFreeVar]

/-- Realizing `restrictToLayout` on a conjunction splits into both conjuncts. -/
theorem realize_restrictToLayout_inf {D : Type w} [L.Structure D] {n : ℕ}
    (φ ψ : L.Formula V) (xs : Fin n ↪ V) (h : LayoutCovers (φ ⊓ ψ) xs) (d : Fin n → D) :
    (restrictToLayout (φ ⊓ ψ) xs h).Realize d ↔
      (restrictToLayout φ xs (layoutCovers_inf_iff.mp h).1).Realize d ∧
      (restrictToLayout ψ xs (layoutCovers_inf_iff.mp h).2).Realize d := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, realize_restrictToLayout_of_elem _ _ _ d d₀,
      realize_restrictToLayout_of_elem _ _ _ d d₀, Formula.realize_inf]
  · have : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, Formula.Realize, Min.min, BoundedFormula.not,
      BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    rw [realize_restrictFreeVar_of_isEmpty φ _ (fun a ↦ layoutIndex xs a.1
          ((layoutCovers_inf_iff.mp h).1 a.1 a.2)) d d default,
      realize_restrictFreeVar_of_isEmpty ψ _ (fun a ↦ layoutIndex xs a.1
          ((layoutCovers_inf_iff.mp h).2 a.1 a.2)) d d default]
    tauto

/-- Realizing `restrictToLayout` on a disjunction splits into both disjuncts. -/
theorem realize_restrictToLayout_sup {D : Type w} [L.Structure D] {n : ℕ}
    (φ ψ : L.Formula V) (xs : Fin n ↪ V) (h : LayoutCovers (φ ⊔ ψ) xs) (d : Fin n → D) :
    (restrictToLayout (φ ⊔ ψ) xs h).Realize d ↔
      (restrictToLayout φ xs (layoutCovers_sup_iff.mp h).1).Realize d ∨
      (restrictToLayout ψ xs (layoutCovers_sup_iff.mp h).2).Realize d := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, realize_restrictToLayout_of_elem _ _ _ d d₀,
      realize_restrictToLayout_of_elem _ _ _ d d₀, Formula.realize_sup]
  · have : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, Formula.Realize, Max.max, BoundedFormula.not,
      BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    rw [realize_restrictFreeVar_of_isEmpty φ _ (fun a ↦ layoutIndex xs a.1
          ((layoutCovers_sup_iff.mp h).1 a.1 a.2)) d d default,
      realize_restrictFreeVar_of_isEmpty ψ _ (fun a ↦ layoutIndex xs a.1
          ((layoutCovers_sup_iff.mp h).2 a.1 a.2)) d d default]
    tauto

/-- Realizing `restrictToLayout` on a negation negates realization. -/
theorem realize_restrictToLayout_not {D : Type w} [L.Structure D] {n : ℕ}
    (φ : L.Formula V) (xs : Fin n ↪ V) (h : LayoutCovers φ.not xs) (d : Fin n → D) :
    (restrictToLayout φ.not xs h).Realize d ↔
      ¬(restrictToLayout φ xs (layoutCovers_not_iff.mp h)).Realize d := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, realize_restrictToLayout_of_elem _ _ _ d d₀,
      Formula.realize_not]
  · have : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, Formula.Realize,
      BoundedFormula.restrictFreeVar, BoundedFormula.Realize, imp_false]
    exact not_congr <| realize_restrictFreeVar_of_isEmpty φ _
      (fun a ↦ layoutIndex xs a.1 ((layoutCovers_not_iff.mp h) a.1 a.2)) d d default

/-- Realizing `restrictToLayout` on an implication gives implication of realizations. -/
theorem realize_restrictToLayout_imp {D : Type w} [L.Structure D] {n : ℕ}
    (φ ψ : L.Formula V) (xs : Fin n ↪ V) (h : LayoutCovers (φ.imp ψ) xs) (d : Fin n → D) :
    (restrictToLayout (φ.imp ψ) xs h).Realize d ↔
      ((restrictToLayout φ xs (layoutCovers_imp_iff.mp h).1).Realize d →
        (restrictToLayout ψ xs (layoutCovers_imp_iff.mp h).2).Realize d) := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, realize_restrictToLayout_of_elem _ _ _ d d₀,
      realize_restrictToLayout_of_elem _ _ _ d d₀, Formula.realize_imp]
  · have : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, Formula.Realize, BoundedFormula.restrictFreeVar,
      BoundedFormula.Realize]
    rw [realize_restrictFreeVar_of_isEmpty φ _ (fun a ↦ layoutIndex xs a.1
          ((layoutCovers_imp_iff.mp h).1 a.1 a.2)) d d default,
      realize_restrictFreeVar_of_isEmpty ψ _ (fun a ↦ layoutIndex xs a.1
          ((layoutCovers_imp_iff.mp h).2 a.1 a.2)) d d default]

/-- Realizing `restrictToLayout` on a relational atom evaluates `RelMap` on `evalTerm`. -/
theorem realize_restrictToLayout_rel {D : Type w} [L.Structure D] {n m : ℕ}
    (R : L.Relations m) (ts : Fin m → L.Term V) (xs : Fin n ↪ V)
    (h : LayoutCovers (R.formula ts) xs) (d : Fin n → D) :
    (restrictToLayout (R.formula ts) xs h).Realize d ↔
      RelMap R fun j ↦ evalTerm (ts j) xs (layoutCovers_rel_iff.mp h j) d := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, Formula.realize_rel]
    have hfun : (fun i ↦ (ts i).realize
        (fun v ↦ if hv : v ∈ Set.range xs then d (layoutIndex xs v hv) else d₀)) =
        fun j ↦ evalTerm (ts j) xs (layoutCovers_rel_iff.mp h j) d := by
      ext j
      exact (realize_restrictTermToLayout_eq (ts j) xs (layoutCovers_rel_iff.mp h j)
        (fun k ↦ by have hk : xs k ∈ Set.range xs := ⟨k, rfl⟩; simp [hk])).symm
    rw [hfun]
  · have hE : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, Formula.Realize, Relations.formula, Relations.boundedFormula,
      BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
    suffices ∀ a b : Fin m → D, RelMap R a ↔ RelMap R b from this _ _
    intro a b
    have hab : a = b := funext fun i ↦ hE.elim (a i)
    rw [hab]

/-- Realizing `restrictToLayout` on an equality atom checks equality of `evalTerm`s. -/
theorem realize_restrictToLayout_equal {D : Type w} [L.Structure D] {n : ℕ}
    (t₁ t₂ : L.Term V) (xs : Fin n ↪ V)
    (h : LayoutCovers (t₁.equal t₂) xs) (d : Fin n → D) :
    (restrictToLayout (t₁.equal t₂) xs h).Realize d ↔
      evalTerm t₁ xs (layoutCovers_equal_iff.mp h).1 d =
      evalTerm t₂ xs (layoutCovers_equal_iff.mp h).2 d := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    let ρ : V → D := fun v ↦ if hv : v ∈ Set.range xs then d (layoutIndex xs v hv) else d₀
    have hρ : ∀ k : Fin n, ρ (xs k) = d k := fun k ↦ by
      simp [ρ]
    rw [realize_restrictToLayout_iff _ xs h hρ, Formula.realize_equal, evalTerm, evalTerm,
      realize_restrictTermToLayout_eq t₁ xs (layoutCovers_equal_iff.mp h).1 hρ,
      realize_restrictTermToLayout_eq t₂ xs (layoutCovers_equal_iff.mp h).2 hρ]
  · have hE : IsEmpty D := not_nonempty_iff.mp hD
    exact hE.elim (evalTerm t₁ xs (layoutCovers_equal_iff.mp h).1 d)

/-- On an empty domain `D`, every universally quantified formula restricted to a layout holds. -/
theorem realize_restrictToLayout_all_of_isEmpty {D : Type w} [L.Structure D] [hE : IsEmpty D]
    {n : ℕ} (φ : L.BoundedFormula V 1) (xs : Fin n ↪ V) (h : LayoutCovers (∀' φ) xs)
    (d : Fin n → D) :
    (restrictToLayout (∀' φ) xs h).Realize d ↔ True := by
  simp only [restrictToLayout, Formula.Realize, BoundedFormula.restrictFreeVar,
    BoundedFormula.Realize, iff_true]
  intro a
  exact hE.elim a

/-- `BoundedFormula.restrictFreeVar` preserves `IsQF`. -/
private theorem isQF_restrictFreeVar {β : Type*} {l : ℕ}
    {φ : L.BoundedFormula V l} (hφ : φ.IsQF) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
    | rel => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
  | imp _ _ ih₁ ih₂ =>
    exact BoundedFormula.IsQF.imp (ih₁ _) (ih₂ _)

/-- `restrictToLayout` preserves quantifier-freeness `IsQF`. -/
theorem isQF_restrictToLayout {n : ℕ} {φ : L.Formula V} (hφ : φ.IsQF)
    (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) :
    (restrictToLayout φ xs hfree).IsQF :=
  isQF_restrictFreeVar hφ _

/-- `LHom.onTerm` preserves `Term.varFinsetLeft`. -/
private theorem varFinsetLeft_onTerm {L' : Language} {l : ℕ} (φ : L →ᴸ L')
    (t : L.Term (V ⊕ Fin l)) :
    (φ.onTerm t).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var a => cases a <;> rfl
  | func f ts ih =>
    simp only [LHom.onTerm, Term.varFinsetLeft]
    exact Finset.biUnion_congr rfl fun i _ ↦ ih i

/-- `LHom.onBoundedFormula` preserves `BoundedFormula.freeVarFinset`. -/
@[simp]
theorem freeVarFinset_onBoundedFormula {L' : Language} {l : ℕ} (φ : L →ᴸ L')
    (ψ : L.BoundedFormula V l) :
    (φ.onBoundedFormula ψ).freeVarFinset = ψ.freeVarFinset := by
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.freeVarFinset,
      varFinsetLeft_onTerm]
  | rel R ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
      Function.comp_apply, varFinsetLeft_onTerm]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, BoundedFormula.freeVarFinset, ih₁, ih₂]
  | all ψ ih =>
    simp only [LHom.onBoundedFormula, BoundedFormula.freeVarFinset, ih]

/-- `LHom.onFormula` preserves `LayoutCovers`. -/
theorem LayoutCovers.onFormula {L' : Language} {n : ℕ} {ψ : L.Formula V} {xs : Fin n ↪ V}
    (hfree : LayoutCovers ψ xs) (φ : L →ᴸ L') :
    LayoutCovers (φ.onFormula ψ) xs := by
  intro v hv
  change v ∈ (φ.onBoundedFormula ψ).freeVarFinset at hv
  rw [freeVarFinset_onBoundedFormula] at hv
  exact hfree v hv

/-- `restrictToLayout` commutes semantically with `LHom.onFormula` on an expansion. -/
theorem realize_restrictToLayout_onFormula {L' : Language} {D : Type w}
    [S : L.Structure D] {S' : L'.Structure D} (φ : L →ᴸ L')
    [@LHom.IsExpansionOn L L' φ D S S'] {n : ℕ}
    (ψ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers ψ xs) (d : Fin n → D) :
    @Formula.Realize L' D S' (Fin n)
        (restrictToLayout (φ.onFormula ψ) xs (hfree.onFormula φ)) d ↔
      (restrictToLayout ψ xs hfree).Realize d := by
  let _ : L'.Structure D := S'
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    let ρ : V → D := fun v ↦ if hv : v ∈ Set.range xs then d (layoutIndex xs v hv) else d₀
    have hρ : ∀ i : Fin n, ρ (xs i) = d i := fun i ↦ by simp [ρ]
    rw [realize_restrictToLayout_iff _ xs _ hρ, realize_restrictToLayout_iff _ xs _ hρ,
      LHom.realize_onFormula]
  · have hE : IsEmpty D := not_nonempty_iff.mp hD
    have hlemma : ∀ {l : ℕ} (θ : L.BoundedFormula V l)
        (f₁ : (φ.onBoundedFormula θ).freeVarFinset → Fin n)
        (f₂ : θ.freeVarFinset → Fin n) (ys : Fin l → D),
        ((φ.onBoundedFormula θ).restrictFreeVar f₁).Realize d ys ↔
          (θ.restrictFreeVar f₂).Realize d ys := by
      intro l θ
      induction θ with
      | falsum => intro _ _ _; rfl
      | equal t₁ _ =>
        intro f₁ _ ys
        simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.restrictFreeVar,
          BoundedFormula.Realize]
        exact hE.elim (((φ.onTerm t₁).restrictVarLeft _).realize (Sum.elim d ys))
      | rel R ts =>
        intro f₁ f₂ ys
        simp only [LHom.onBoundedFormula, Relations.boundedFormula,
          BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
        suffices ∀ a b : Fin _ → D, RelMap (φ.onRelation R) a ↔ RelMap R b from this _ _
        intro a b
        have hab : a = b := funext fun i ↦ hE.elim (a i)
        rw [hab, LHom.map_onRelation]
      | imp _ _ ih₁ ih₂ =>
        intro f₁ f₂ ys
        simp only [LHom.onBoundedFormula, BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
        rw [ih₁ _ _ ys, ih₂ _ _ ys]
      | all _ _ =>
        intro _ _ _
        simp only [LHom.onBoundedFormula, BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
        exact ⟨fun _ a ↦ hE.elim a, fun _ a ↦ hE.elim a⟩
    exact hlemma ψ _ _ default

end RestrictToLayout

/-! ### Typed quantifiers in `FirstOrder.Language.Formula` -/

section TypedQuantifiers

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]

/-- Bind a single named free variable `x : V` as de Bruijn variable `0` in a formula. -/
def bindVar (x : V) (φ : L.Formula V) : L.BoundedFormula V 1 :=
  BoundedFormula.relabel (fun v : V ↦ if v = x then Sum.inr 0 else Sum.inl v) φ

/-- Semantics of `bindVar`: evaluates `φ` with `x` updated to `d`. -/
@[simp]
theorem realize_bindVar {D : Type w} [L.Structure D] (x : V) (φ : L.Formula V)
    (v : V → D) (xs : Fin 1 → D) :
    (bindVar x φ).Realize v xs ↔ φ.Realize (Function.update v x (xs 0)) := by
  simp only [bindVar, BoundedFormula.realize_relabel, Formula.Realize]
  have hfn : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ fun w ↦ if w = x then Sum.inr 0 else Sum.inl w) =
      Function.update v x (xs 0) := by
    ext w
    by_cases hwx : w = x
    · subst hwx; simp
    · simp [hwx]
  have hxs : xs ∘ Fin.natAdd 1 = default := funext finZeroElim
  rw [hfn, hxs]

/-- Helper: `varFinsetLeft` of a term relabeled by `bindVar`. -/
private theorem varFinsetLeft_relabel_bindVar {l : ℕ} (x : V) (t : L.Term (V ⊕ Fin l)) :
    (t.relabel (BoundedFormula.relabelAux
      (fun v : V ↦ if v = x then Sum.inr (0 : Fin 1) else Sum.inl v) l)).varFinsetLeft =
      t.varFinsetLeft.erase x := by
  induction t with
  | var a =>
    cases a with
    | inl v =>
      by_cases hvx : v = x
      · subst hvx
        simp [BoundedFormula.relabelAux]
      · simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl, hvx,
          ↓reduceIte, Equiv.sumAssoc_apply_inl_inl, Term.varFinsetLeft]
        exact (Finset.erase_eq_of_notMem (by simp [Ne.symm hvx])).symm
    | inr k =>
      simp [BoundedFormula.relabelAux]
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft]
    rw [Finset.erase_biUnion]
    exact Finset.biUnion_congr rfl fun i _ ↦ ih i

/-- Helper: `castLE` does not change `freeVarFinset`. -/
private theorem freeVarFinset_castLE :
    ∀ {a b : ℕ} (h : a ≤ b) (ψ : L.BoundedFormula V a),
      (ψ.castLE h).freeVarFinset = ψ.freeVarFinset := by
  have ht : ∀ {m k : ℕ} (hm : m ≤ k) (t : L.Term (V ⊕ Fin m)),
      (t.relabel (Sum.map id (Fin.castLE hm))).varFinsetLeft = t.varFinsetLeft := by
    intro m k hm t
    induction t with
    | var v => cases v <;> rfl
    | func f ts iht =>
      simp only [Term.relabel, Term.varFinsetLeft]
      exact Finset.biUnion_congr rfl fun i _ ↦ iht i
  intro a b h ψ
  induction ψ generalizing b with
  | falsum => rfl
  | equal t₁ t₂ => simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ht]
  | rel R ts =>
    simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, Function.comp_apply, ht]
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.castLE, ih₁ h, ih₂ h]
  | all _ ih =>
    simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset]
    exact ih (Nat.succ_le_succ h)

/-- Helper: `freeVarFinset` of `BoundedFormula.relabel` binding `x`. -/
private theorem freeVarFinset_relabel_bindVar {l : ℕ} (x : V) (φ : L.BoundedFormula V l) :
    (BoundedFormula.relabel
      (fun v : V ↦ if v = x then Sum.inr (0 : Fin 1) else Sum.inl v) φ).freeVarFinset =
      φ.freeVarFinset.erase x := by
  induction φ with
  | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      varFinsetLeft_relabel_bindVar, Finset.erase_union_distrib]
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      varFinsetLeft_relabel_bindVar]
    rw [Finset.erase_biUnion]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset] at *
    rw [ih₁, ih₂, Finset.erase_union_distrib]
  | all φ ih =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      freeVarFinset_castLE] at *
    exact ih

/-- The free variables of `bindVar x φ` are `φ.freeVarFinset.erase x`. -/
@[simp]
theorem freeVarFinset_bindVar (x : V) (φ : L.Formula V) :
    (bindVar x φ).freeVarFinset = φ.freeVarFinset.erase x :=
  freeVarFinset_relabel_bindVar x φ

/-- Typed universal quantification $\forall x : \psi$ relativized to $\tau_x$ (`main.tex:135`). -/
def typedAll (T : TypeSignature L ι) (varType : V → ι) (x : V) (ψ : L.Formula V) : L.Formula V :=
  ∀' (((T.typePred (varType x)).boundedFormula₁ (&0)).imp (bindVar x ψ))

/-- Typed existential quantification $\exists x : \psi$ relativized to $\tau_x$
(`main.tex:135`). -/
def typedEx (T : TypeSignature L ι) (varType : V → ι) (x : V) (ψ : L.Formula V) : L.Formula V :=
  ∃' (((T.typePred (varType x)).boundedFormula₁ (&0)) ⊓ (bindVar x ψ))

/-- Helper: `Fin.snoc (default : Fin 0 → D) e` equals `![e]`. -/
private theorem fin_snoc_default {D : Type w} (e : D) :
    Fin.snoc (default : Fin 0 → D) e = ![e] := by
  ext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  rfl

/-- Semantics of `typedAll`: universal quantification restricted to $\tau_x^S$. -/
@[simp]
theorem realize_typedAll {D : Type w} [L.Structure D]
    (T : TypeSignature L ι) (varType : V → ι) (x : V) (ψ : L.Formula V) (v : V → D) :
    (typedAll T varType x ψ).Realize v ↔
      ∀ d ∈ T.typeInterp D (varType x), ψ.Realize (Function.update v x d) := by
  simp [typedAll, Formula.Realize, TypeSignature.typeInterp, fin_snoc_default]

/-- Semantics of `typedEx`: existential quantification restricted to $\tau_x^S$. -/
@[simp]
theorem realize_typedEx {D : Type w} [L.Structure D]
    (T : TypeSignature L ι) (varType : V → ι) (x : V) (ψ : L.Formula V) (v : V → D) :
    (typedEx T varType x ψ).Realize v ↔
      ∃ d ∈ T.typeInterp D (varType x), ψ.Realize (Function.update v x d) := by
  simp [typedEx, Formula.Realize, TypeSignature.typeInterp, fin_snoc_default]

/-- Free variables of `typedAll T varType x ψ` are `ψ.freeVarFinset.erase x`. -/
@[simp]
theorem freeVarFinset_typedAll (T : TypeSignature L ι) (varType : V → ι) (x : V)
    (ψ : L.Formula V) :
    (typedAll T varType x ψ).freeVarFinset = ψ.freeVarFinset.erase x := by
  simp [typedAll, Relations.boundedFormula₁, Relations.boundedFormula]

/-- Free variables of `typedEx T varType x ψ` are `ψ.freeVarFinset.erase x`. -/
@[simp]
theorem freeVarFinset_typedEx (T : TypeSignature L ι) (varType : V → ι) (x : V)
    (ψ : L.Formula V) :
    (typedEx T varType x ψ).freeVarFinset = ψ.freeVarFinset.erase x := by
  simp [typedEx, Min.min, BoundedFormula.ex, BoundedFormula.not,
    Relations.boundedFormula₁, Relations.boundedFormula]

/-- Removing `xs i` from `xs` covers `typedAll T varType (xs i) ψ` whenever `xs` covers `ψ`. -/
theorem LayoutCovers.typedAll {n : ℕ} (T : TypeSignature L ι) (varType : V → ι)
    {ψ : L.Formula V} {xs : Fin (n + 1) ↪ V} (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) :
    LayoutCovers (typedAll T varType (xs i) ψ) (removeLayout xs i) := by
  intro v hv
  rw [freeVarFinset_typedAll, Finset.mem_erase] at hv
  obtain ⟨hne, hvψ⟩ := hv
  obtain ⟨k, rfl⟩ := hfree v hvψ
  have hki : k ≠ i := fun h ↦ hne (by rw [h])
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
  exact ⟨j, rfl⟩

/-- Removing `xs i` from `xs` covers `typedEx T varType (xs i) ψ` whenever `xs` covers `ψ`. -/
theorem LayoutCovers.typedEx {n : ℕ} (T : TypeSignature L ι) (varType : V → ι)
    {ψ : L.Formula V} {xs : Fin (n + 1) ↪ V} (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) :
    LayoutCovers (typedEx T varType (xs i) ψ) (removeLayout xs i) := by
  intro v hv
  rw [freeVarFinset_typedEx, Finset.mem_erase] at hv
  obtain ⟨hne, hvψ⟩ := hv
  obtain ⟨k, rfl⟩ := hfree v hvψ
  have hki : k ≠ i := fun h ↦ hne (by rw [h])
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
  exact ⟨j, rfl⟩

/-- Realization of `restrictToLayout` on `typedAll T varType (xs i) ψ` without requiring `D` to be
nonempty. -/
theorem realize_restrictToLayout_typedAll {D : Type w} [L.Structure D] {n : ℕ}
    (T : TypeSignature L ι) (varType : V → ι) (ψ : L.Formula V)
    (xs : Fin (n + 1) ↪ V) (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) (d : Fin n → D) :
    (restrictToLayout (typedAll T varType (xs i) ψ) (removeLayout xs i)
      (hfree.typedAll T varType i)).Realize d ↔
      ∀ e ∈ T.typeInterp D (varType (xs i)),
        (restrictToLayout ψ xs hfree).Realize (Fin.insertNth i e d) := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, realize_typedAll]
    refine forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
    refine (realize_restrictToLayout_iff ψ xs hfree fun k ↦ ?_).symm
    by_cases hk : k = i
    · subst hk
      simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      have hne : xs (i.succAbove j) ≠ xs i := fun h ↦ Fin.succAbove_ne i j (xs.injective h)
      have hmem : xs (i.succAbove j) ∈ Set.range (removeLayout xs i) := ⟨j, rfl⟩
      have hidx : layoutIndex (removeLayout xs i) (xs (i.succAbove j)) hmem = j :=
        layoutIndex_apply (removeLayout xs i) j
      simp [hne, hidx]
  · have hE : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, typedAll, Formula.Realize, BoundedFormula.restrictFreeVar,
      BoundedFormula.Realize]
    exact ⟨fun _ e _ ↦ hE.elim e, fun _ e ↦ hE.elim e⟩

/-- Realization of `restrictToLayout` on `typedEx T varType (xs i) ψ` without requiring `D` to be
nonempty. -/
theorem realize_restrictToLayout_typedEx {D : Type w} [L.Structure D] {n : ℕ}
    (T : TypeSignature L ι) (varType : V → ι) (ψ : L.Formula V)
    (xs : Fin (n + 1) ↪ V) (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) (d : Fin n → D) :
    (restrictToLayout (typedEx T varType (xs i) ψ) (removeLayout xs i)
      (hfree.typedEx T varType i)).Realize d ↔
      ∃ e ∈ T.typeInterp D (varType (xs i)),
        (restrictToLayout ψ xs hfree).Realize (Fin.insertNth i e d) := by
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    rw [realize_restrictToLayout_of_elem _ _ _ d d₀, realize_typedEx]
    refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
    refine (realize_restrictToLayout_iff ψ xs hfree fun k ↦ ?_).symm
    by_cases hk : k = i
    · subst hk
      simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      have hne : xs (i.succAbove j) ≠ xs i := fun h ↦ Fin.succAbove_ne i j (xs.injective h)
      have hmem : xs (i.succAbove j) ∈ Set.range (removeLayout xs i) := ⟨j, rfl⟩
      have hidx : layoutIndex (removeLayout xs i) (xs (i.succAbove j)) hmem = j :=
        layoutIndex_apply (removeLayout xs i) j
      simp [hne, hidx]
  · have hE : IsEmpty D := not_nonempty_iff.mp hD
    simp only [restrictToLayout, typedEx, BoundedFormula.ex, Min.min, BoundedFormula.not,
      Formula.Realize, BoundedFormula.restrictFreeVar, BoundedFormula.Realize,
      imp_false, not_forall, Classical.not_not]
    exact ⟨fun ⟨e, _⟩ ↦ hE.elim e, fun ⟨e, _⟩ ↦ hE.elim e⟩

/-! ### Iterated typed quantifiers over a variable layout -/

/-- Bind variable `0 : Fin (n + 1)` as de Bruijn variable `&0`, shifting remaining free variables
to `Fin n`. -/
def bindZero {n : ℕ} (φ : L.Formula (Fin (n + 1))) : L.BoundedFormula (Fin n) 1 :=
  BoundedFormula.relabel (Fin.cases (Sum.inr 0) (fun i ↦ Sum.inl i)) φ

/-- Semantics of `bindZero`. -/
@[simp]
theorem realize_bindZero {D : Type w} [L.Structure D] {n : ℕ}
    (φ : L.Formula (Fin (n + 1))) (tail : Fin n → D) (e : D) :
    (bindZero φ).Realize tail ![e] ↔ φ.Realize (Fin.cons e tail) := by
  simp only [bindZero, BoundedFormula.realize_relabel, Formula.Realize]
  have hfn : (Sum.elim tail (![e] ∘ Fin.castAdd 0) ∘
      Fin.cases (Sum.inr (0 : Fin 1)) (fun i ↦ Sum.inl i)) = Fin.cons e tail := by
    ext k
    refine Fin.cases ?_ ?_ k <;> simp
  have hxs : ![e] ∘ Fin.natAdd 1 = default := funext finZeroElim
  rw [hfn, hxs]

/-- Universally quantify a formula $\varphi : L.\mathrm{Formula}\ (\mathrm{Fin}\ n)$ over all
typed variables $x_1, \dots, x_n$ in a layout, producing a closed `L.Sentence`
(`main.tex:680`). -/
def typedAllsTuple {n : ℕ} (T : TypeSignature L ι) (types : Fin n → ι) :
    L.Formula (Fin n) → L.Sentence :=
  match n with
  | 0 => fun φ ↦ φ.relabel Fin.elim0
  | _ + 1 => fun φ ↦
      typedAllsTuple T (fun i ↦ types i.succ)
        (∀' (((T.typePred (types 0)).boundedFormula₁ (&0)).imp (bindZero φ)))

/-- Existentially quantify a formula $\varphi : L.\mathrm{Formula}\ (\mathrm{Fin}\ n)$ over all
typed variables $x_1, \dots, x_n$, producing a closed `L.Sentence` (`main.tex:680`). -/
def typedExsTuple {n : ℕ} (T : TypeSignature L ι) (types : Fin n → ι) :
    L.Formula (Fin n) → L.Sentence :=
  match n with
  | 0 => fun φ ↦ φ.relabel Fin.elim0
  | _ + 1 => fun φ ↦
      typedExsTuple T (fun i ↦ types i.succ)
        (∃' (((T.typePred (types 0)).boundedFormula₁ (&0)) ⊓ (bindZero φ)))

/-- Realization of `typedAllsTuple`: holds iff `φ` holds on all typed tuples. -/
theorem realize_typedAllsTuple {D : Type w} [L.Structure D] :
    ∀ {n : ℕ} (T : TypeSignature L ι) (types : Fin n → ι) (φ : L.Formula (Fin n)),
      D ⊨ typedAllsTuple T types φ ↔
        ∀ d : Fin n → D, (∀ i : Fin n, d i ∈ T.typeInterp D (types i)) → φ.Realize d
  | 0, T, types, φ => by
    simp only [typedAllsTuple, Sentence.Realize, Formula.realize_relabel]
    constructor
    · intro h d _
      have heq : d = (default : Empty → D) ∘ Fin.elim0 := funext finZeroElim
      rwa [heq]
    · intro h
      exact h ((default : Empty → D) ∘ Fin.elim0) (fun i ↦ Fin.elim0 i)
  | n + 1, T, types, φ => by
    simp only [typedAllsTuple]
    rw [realize_typedAllsTuple T (fun i ↦ types i.succ)]
    simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₁, fin_snoc_default, realize_bindZero,
      TypeSignature.mem_typeInterp_iff]
    constructor
    · intro h d hd
      have hcons : Fin.cons (d 0) (Fin.tail d) = d := Fin.cons_self_tail d
      simpa [hcons] using h (Fin.tail d) (fun i ↦ hd i.succ) (d 0) (hd 0)
    · intro h tail htail e he
      exact h (Fin.cons e tail) (Fin.cases he htail)

/-- Realization of `typedExsTuple`: holds iff `φ` holds on some typed tuple. -/
theorem realize_typedExsTuple {D : Type w} [L.Structure D] :
    ∀ {n : ℕ} (T : TypeSignature L ι) (types : Fin n → ι) (φ : L.Formula (Fin n)),
      D ⊨ typedExsTuple T types φ ↔
        ∃ d : Fin n → D, (∀ i : Fin n, d i ∈ T.typeInterp D (types i)) ∧ φ.Realize d
  | 0, T, types, φ => by
    simp only [typedExsTuple, Sentence.Realize, Formula.realize_relabel]
    constructor
    · intro h
      exact ⟨(default : Empty → D) ∘ Fin.elim0, fun i ↦ Fin.elim0 i, h⟩
    · rintro ⟨d, _, hd⟩
      have heq : (default : Empty → D) ∘ Fin.elim0 = d := funext finZeroElim
      rwa [heq]
  | n + 1, T, types, φ => by
    simp only [typedExsTuple]
    rw [realize_typedExsTuple T (fun i ↦ types i.succ)]
    simp only [Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₁, fin_snoc_default, realize_bindZero,
      TypeSignature.mem_typeInterp_iff]
    constructor
    · rintro ⟨tail, htail, e, he, hφ⟩
      exact ⟨Fin.cons e tail, Fin.cases he htail, hφ⟩
    · rintro ⟨d, hd, hφ⟩
      have hcons : Fin.cons (d 0) (Fin.tail d) = d := Fin.cons_self_tail d
      exact ⟨Fin.tail d, fun i ↦ hd i.succ, d 0, hd 0, by rwa [hcons]⟩

/-- Universally quantify `φ : L.Formula V` over all typed variables in a covering layout
`xs : Fin n ↪ V`, yielding a closed `L.Sentence` $\forall \vec{x},\; \phi$ (`main.tex:680`). -/
def typedAlls {n : ℕ} (T : TypeSignature L ι) (varType : V → ι)
    (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) : L.Sentence :=
  typedAllsTuple T (fun i ↦ varType (xs i)) (restrictToLayout φ xs hfree)

/-- Existentially quantify `φ : L.Formula V` over all typed variables in a covering layout
`xs : Fin n ↪ V`, yielding a closed `L.Sentence` $\exists \vec{x},\; \phi$ (`main.tex:680`). -/
def typedExs {n : ℕ} (T : TypeSignature L ι) (varType : V → ι)
    (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) : L.Sentence :=
  typedExsTuple T (fun i ↦ varType (xs i)) (restrictToLayout φ xs hfree)

/-- Realization of `typedAlls`. -/
theorem realize_typedAlls {D : Type w} [L.Structure D] {n : ℕ}
    (T : TypeSignature L ι) (varType : V → ι)
    (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) :
    D ⊨ typedAlls T varType φ xs hfree ↔
      ∀ d ∈ tupleDomain T varType D xs, (restrictToLayout φ xs hfree).Realize d :=
  realize_typedAllsTuple T (fun i ↦ varType (xs i)) (restrictToLayout φ xs hfree)

/-- Realization of `typedExs`. -/
theorem realize_typedExs {D : Type w} [L.Structure D] {n : ℕ}
    (T : TypeSignature L ι) (varType : V → ι)
    (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) :
    D ⊨ typedExs T varType φ xs hfree ↔
      ∃ d ∈ tupleDomain T varType D xs, (restrictToLayout φ xs hfree).Realize d :=
  realize_typedExsTuple T (fun i ↦ varType (xs i)) (restrictToLayout φ xs hfree)

end TypedQuantifiers

/-! ### Model Expansion (MX) and semantic grounding (`main.tex:138-153`) -/

section ModelExpansion

variable {L₀ L₁ : Language}

/-- The set $MX(\phi, S_0)$ of model expansions of a partial structure `S₀ : L₀.Structure D` to
structures `S₁ : L₁.Structure D` on the same domain `D` such that $S_0 \cup S_1 \models \phi$
(`main.tex:138-146`). -/
def modelExpansions (φ : (L₀.sum L₁).Sentence) (D : Type w) [S₀ : L₀.Structure D] :
    Set (L₁.Structure D) :=
  { S₁ : L₁.Structure D |
      @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁) φ }

/-- Membership characterization for `modelExpansions`. -/
@[simp]
theorem mem_modelExpansions_iff {φ : (L₀.sum L₁).Sentence} {D : Type w} [S₀ : L₀.Structure D]
    {S₁ : L₁.Structure D} :
    S₁ ∈ modelExpansions φ D ↔
      @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁) φ := by
  rfl

/-- A sentence $\psi$ in $L_1[[D]]$ (uninterpreted vocabulary augmented with domain constants) is
a *valid grounding* of $\phi$ with respect to $S_0$ iff $S_1 \models \psi \iff
S_1 \in MX(\phi, S_0)$ for every expansion $S_1$ (`main.tex:148-153`). -/
def IsGroundingFor (φ : (L₀.sum L₁).Sentence) (D : Type w) [L₀.Structure D]
    (ψ : L₁[[D]].Sentence) : Prop :=
  ∀ S₁ : L₁.Structure D,
    @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁) ψ ↔
      S₁ ∈ modelExpansions φ D

/-- Characterization of `IsGroundingFor`. -/
theorem isGroundingFor_iff {φ : (L₀.sum L₁).Sentence} {D : Type w} [S₀ : L₀.Structure D]
    {ψ : L₁[[D]].Sentence} :
    IsGroundingFor φ D ψ ↔
      ∀ S₁ : L₁.Structure D,
        @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁) ψ ↔
          @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁) φ := by
  rfl

/-- Grounding equivalence is preserved under logical equivalence in `L₁[[D]]`. -/
theorem IsGroundingFor.congr {φ : (L₀.sum L₁).Sentence} {D : Type w} [L₀.Structure D]
    {ψ₁ ψ₂ : L₁[[D]].Sentence} (h : IsGroundingFor φ D ψ₁)
    (heq : ∀ S₁ : L₁.Structure D,
      @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁) ψ₁ ↔
        @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁) ψ₂) :
    IsGroundingFor φ D ψ₂ :=
  fun S₁ ↦ (heq S₁).symm.trans (h S₁)

end ModelExpansion

end Papers.arxiv_2408_07980

end
