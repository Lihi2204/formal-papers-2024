module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adonai Schlup Sant'Anna, "Nobody needs
   equations", arXiv:2410.19976, https://arxiv.org/abs/2410.19976. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19976.SyntaxAndAxioms

/-!
# Finite-Ordinal Multiplicity, $\mathrm{ZFA}$ Cumulative Hierarchies, and Quantum Indiscernibility

This module formalizes under standard Lean axioms finite-ordinal non-uniqueness, Zermelo–Fraenkel
set theory with atoms ($\mathrm{ZFA}$), non-transitive $Z\Phi$-models violating Leibniz's Principle
of the Identity of Indiscernibles (LPII), and quasi-set macroscopic/microscopic atom models from
Adonai Schlup Sant'Anna's *"Nobody needs equations"* (`arXiv:2410.19976`).

1. **Finite ordinals in $Z\Phi$**: `IsZPhiFiniteOrdinal`, uniqueness under extensionality
   (`isZPhiFiniteOrdinal_unique_of_extensional`), existence
   (`exists_isZPhiFiniteOrdinal_of_infinity`), and multiplicity (`dupMemRel`,
   `exists_distinct_isZPhiFiniteOrdinal_zfaSets`).
2. **First-order $\mathrm{ZFA}$ and cumulative hierarchy in `ZFSet.{2}`**: `ZFABoundedFormula`,
   `ZFAAxiom`, `IsZFAModel`, `pureKernel` inside `ambientUniv`, `zfaAtom`, `zfaAtoms S`, `zfaSets S`
   inside `zfaUniverse S`, `mem_zfaSets_iff`, `isZFAModel_zfaUniverse`, and
   `sep_transitiveClosure_disjoint_zfaAtoms_eq_pureKernel`.
3. **Unified non-transitive $Z\Phi$-models**: `quasiSetUniverse S_M S_m` models $Z\Phi$ when
   `Disjoint S_M S_m` (`isZPhiModel_quasiSetUniverse`), giving `isZPhiModel_zfaSets`,
   `not_isTransitive_zfaSets`, `indiscernible_singletons_and_not_substitutive` (`S_M = ∅`), and
   `quasiSetUniverse_macro_micro_dichotomy` (`S_M, S_m` nonempty disjoint).
4. **Disproofs of literal unclosed unions**: `not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms`,
   `not_satisfiesZPhiAxiom_pair_and_power_union_powerset`, and
   `not_isZPhiModel_pureKernel_union_powerset_zfaAtoms`.

## Main declarations

- `IsZPhiFiniteOrdinal`, `isZPhiFiniteOrdinal_unique_of_extensional`,
  `exists_isZPhiFiniteOrdinal_of_infinity`, `dupMemRel`, `isZPhiModel_dupMemRel`
- `ZFABoundedFormula`, `ZFAAxiom`, `SatisfiesZFAAxiom`, `IsZFAModel`
- `pureKernel`, `zfaAtom`, `zfaAtoms`, `zfaSets`, `zfaUniverse`, `mem_zfaSets_iff`,
  `isZFAModel_zfaUniverse`
- `quasiSetUniverse`, `isZPhiModel_quasiSetUniverse`, `isZPhiModel_zfaSets`,
  `indiscernible_singletons_and_not_substitutive`, `exists_distinct_isZPhiFiniteOrdinal_zfaSets`,
  `quasiSetUniverse_macro_micro_dichotomy`
- `not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms`,
  `not_satisfiesZPhiAxiom_pair_and_power_union_powerset`,
  `not_isZPhiModel_pureKernel_union_powerset_zfaAtoms`

## Source correspondence

- Section 4 (line 192) of `main.tex`: `IsZPhiFiniteOrdinal`,
  `isZPhiFiniteOrdinal_unique_of_extensional`, `exists_isZPhiFiniteOrdinal_of_infinity`,
  `isZPhiModel_dupMemRel`, `exists_distinct_isZPhiFiniteOrdinal_dupMemRel`,
  `exists_distinct_isZPhiFiniteOrdinal_zfaSets`.
- Section 6, line 288 and items 1–5 (lines 294–303): `ZFABoundedFormula`, `ZFAAxiom`, `IsZFAModel`,
  `pureKernel`, `zfaAtoms`, `zfaSets`, `zfaUniverse`, `isZFAModel_zfaUniverse`,
  `sep_transitiveClosure_disjoint_zfaAtoms_eq_pureKernel`.
- Section 6, items 5–8 (lines 302–309) and line 312: `quasiSetUniverse`,
  `isZPhiModel_quasiSetUniverse`, `isZPhiModel_zfaSets`, `not_isTransitive_zfaSets`,
  `indiscernible_singletons_and_not_substitutive`, `quasiSetUniverse_macro_micro_dichotomy`.

## Formalization Notes

In `arXiv:2410.19976v1`, Section 6 (items 2, 4, and 6, lines 296, 300, and 304) uses compressed
union notation when sketching the $\mathrm{ZFA}$ and atom-dropped $Z\Phi$ universes:

1. **Items 2 and 6 (lines 296 and 304)**: For the pure-set class $s$ (`pureKernel`) and a nonempty
   finite atom set $a$ (`zfaAtoms S`), literal $s \cup a$ fails $\mathrm{ZFA}$ Pairing
   (`not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms`) and literal $s \cup \wp(a)$ fails
   $Z\Phi$ Pairing, Powerset, Infinity, and Replacement
   (`not_satisfiesZPhiAxiom_pair_and_power_union_powerset`,
   `not_isZPhiModel_pureKernel_union_powerset_zfaAtoms`). Taking the full cumulative $\mathrm{ZFA}$
   hierarchy `zfaSets S` (line 312) repairs both (`isZFAModel_zfaUniverse`, `isZPhiModel_zfaSets`).
2. **Item 4 (line 300)**: In $\mathrm{ZFA}$ with two or more atoms, `Similar` agrees with `=` on
   sets (`similar_zfaUniverse_iff_eq_of_mem_zfaSets`) while identifying distinct empty atoms
   (`similar_zfaUniverse_atoms_and_ne`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal
open scoped ZFSet

namespace Papers.arxiv_2410_19976

universe u v w w'

/-! ### 1. Finite ordinals in $Z\Phi$: uniqueness under extensionality vs. multiplicity -/

/-- Recursive pure-membership predicate characterizing the $n$-th von Neumann finite ordinal in an
arbitrary binary membership structure `(U, memRel)` of $Z\Phi$. -/
def IsZPhiFiniteOrdinal {U : Type w} (memRel : U → U → Prop) : ℕ → U → Prop
  | 0, x => ∀ t : U, ¬ memRel t x
  | n + 1, x => ∃ y : U, IsZPhiFiniteOrdinal memRel n y ∧
      ∀ t : U, memRel t x ↔ (memRel t y ∨ Similar memRel t y)
/-- Unfolding equation for `IsZPhiFiniteOrdinal` at `0`. -/
theorem isZPhiFiniteOrdinal_zero_def {U : Type w} (memRel : U → U → Prop) (x : U) :
    IsZPhiFiniteOrdinal memRel 0 x = ∀ t : U, ¬ memRel t x := rfl
/-- Characterization of `0`-th finite ordinals in $Z\Phi$ as `memRel`-empty elements. -/
@[simp, grind =] theorem isZPhiFiniteOrdinal_zero_iff {U : Type w} {memRel : U → U → Prop} {x : U} :
    IsZPhiFiniteOrdinal memRel 0 x ↔ ∀ t : U, ¬ memRel t x := Iff.rfl
/-- Unfolding equation for `IsZPhiFiniteOrdinal` at `n + 1`. -/
theorem isZPhiFiniteOrdinal_succ_def {U : Type w} (memRel : U → U → Prop) (n : ℕ) (x : U) :
    IsZPhiFiniteOrdinal memRel (n + 1) x = ∃ y : U, IsZPhiFiniteOrdinal memRel n y ∧
      ∀ t : U, memRel t x ↔ (memRel t y ∨ Similar memRel t y) := rfl
/-- Characterization of `(n + 1)`-st finite ordinals in $Z\Phi$ as similarity-successors. -/
@[simp, grind =] theorem isZPhiFiniteOrdinal_succ_iff {U : Type w} {memRel : U → U → Prop}
    {n : ℕ} {x : U} : IsZPhiFiniteOrdinal memRel (n + 1) x ↔
      ∃ y : U, IsZPhiFiniteOrdinal memRel n y ∧
        ∀ t : U, memRel t x ↔ (memRel t y ∨ Similar memRel t y) := Iff.rfl
/-- Any two witnesses of `IsZPhiFiniteOrdinal memRel n` are `Similar` in `(U, memRel)`. -/
theorem isZPhiFiniteOrdinal_similar {U : Type w} {memRel : U → U → Prop} :
    ∀ {n : ℕ} {x y : U},
      IsZPhiFiniteOrdinal memRel n x → IsZPhiFiniteOrdinal memRel n y → Similar memRel x y
  | 0, _, _, hx, hy => fun t ↦ ⟨fun h ↦ (hx t h).elim, fun h ↦ (hy t h).elim⟩
  | _ + 1, _, _, ⟨_, hx₀, hx⟩, ⟨_, hy₀, hy⟩ => by
      have hsim := isZPhiFiniteOrdinal_similar hx₀ hy₀; intro t; rw [hx t, hy t]
      exact or_congr (hsim t)
        ⟨fun h ↦ similar_trans h hsim, fun h ↦ similar_trans h (similar_symm hsim)⟩
/-- `IsZPhiFiniteOrdinal memRel n` is invariant under `Similar memRel`. -/
theorem isZPhiFiniteOrdinal_iff_of_similar {U : Type w} {memRel : U → U → Prop} {n : ℕ} {x y : U}
    (hxy : Similar memRel x y) :
    IsZPhiFiniteOrdinal memRel n x ↔ IsZPhiFiniteOrdinal memRel n y := by
  cases n with
  | zero => exact forall_congr' fun t ↦ not_congr (hxy t)
  | succ _ =>
      exact exists_congr fun _ ↦ and_congr_right' <| forall_congr' fun t ↦ iff_congr (hxy t) Iff.rfl
/-- In any extensional structure `(U, memRel)`, each `n`-th $Z\Phi$-finite ordinal is unique. -/
theorem isZPhiFiniteOrdinal_unique_of_extensional {U : Type w} {memRel : U → U → Prop}
    (hext : ∀ a b : U, Similar memRel a b → a = b) {n : ℕ} {x y : U}
    (hx : IsZPhiFiniteOrdinal memRel n x) (hy : IsZPhiFiniteOrdinal memRel n y) : x = y :=
  hext x y (isZPhiFiniteOrdinal_similar hx hy)
/-- Under `zphi2EmptySet`, a `0`-th finite ordinal exists in `(U, memRel)`. -/
theorem exists_isZPhiFiniteOrdinal_zero_of_empty {U : Type w} {memRel : U → U → Prop}
    (hemp : SatisfiesZPhiAxiom memRel .zphi2EmptySet) :
    ∃ x : U, IsZPhiFiniteOrdinal memRel 0 x := hemp
/-- Under `zphi7Infinity`, every `n : ℕ` admits a witness of `IsZPhiFiniteOrdinal memRel n`. -/
theorem exists_isZPhiFiniteOrdinal_of_infinity {U : Type w} {memRel : U → U → Prop}
    (hinf : SatisfiesZPhiAxiom memRel .zphi7Infinity) (n : ℕ) :
    ∃ x : U, IsZPhiFiniteOrdinal memRel n x := by
  obtain ⟨I, ⟨e, he, heI⟩, hstep⟩ := hinf
  suffices ∀ m : ℕ, ∃ x : U, memRel x I ∧ IsZPhiFiniteOrdinal memRel m x from
    let ⟨x, _, hx⟩ := this n; ⟨x, hx⟩
  intro m; induction m with
  | zero => exact ⟨e, heI, he⟩
  | succ _ ih =>
      obtain ⟨y, hyI, hy⟩ := ih; obtain ⟨s, hsI, hs⟩ := hstep y hyI; exact ⟨s, hsI, y, hy, hs⟩
/-- Every model of $Z\Phi$ contains an `n`-th finite ordinal for each `n : ℕ`. -/
theorem exists_isZPhiFiniteOrdinal_of_isZPhiModel {U : Type w} {memRel : U → U → Prop}
    (hM : IsZPhiModel memRel) (n : ℕ) : ∃ x : U, IsZPhiFiniteOrdinal memRel n x :=
  exists_isZPhiFiniteOrdinal_of_infinity (hM .zphi7Infinity) n
/-- On `(ZFSet.{u}, ∈)`, `(n : Ordinal.{u}).toZFSet` is the unique `n`-th $Z\Phi$-finite ordinal. -/
theorem isZPhiFiniteOrdinal_natCast_toZFSet (n : ℕ) :
    IsZPhiFiniteOrdinal ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) n (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero => intro t; simp
  | succ n ih =>
      refine ⟨(n : Ordinal.{u}).toZFSet, ih, fun t ↦ ?_⟩
      change t ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ↔ t ∈ (n : Ordinal.{u}).toZFSet ∨
        Similar ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) t (n : Ordinal.{u}).toZFSet
      rw [Nat.cast_add_one, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff, or_comm]
      exact or_congr_right ⟨fun h ↦ h ▸ similar_refl _, fun h ↦ ZFSet.ext h⟩

/-- Product blowup relation pulling back `memRel` along `Prod.fst : U × I → U`. -/
def dupMemRel {U : Type w} (memRel : U → U → Prop) (I : Type w') (p q : U × I) : Prop :=
  memRel p.1 q.1
/-- Unfolding equation for `dupMemRel`. -/
theorem dupMemRel_def {U : Type w} (memRel : U → U → Prop) (I : Type w') (p q : U × I) :
    dupMemRel memRel I p q = memRel p.1 q.1 := rfl
/-- Characterization of `dupMemRel` via first coordinates. -/
@[simp, grind =] theorem dupMemRel_iff {U : Type w} {memRel : U → U → Prop} {I : Type w'}
    {p q : U × I} : dupMemRel memRel I p q ↔ memRel p.1 q.1 := Iff.rfl
/-- When `I` is nonempty, similarity for `dupMemRel memRel I` depends only on first coordinates. -/
theorem similar_dupMemRel_iff {U : Type w} {memRel : U → U → Prop} {I : Type w'}
    [Nonempty I] {p q : U × I} : Similar (dupMemRel memRel I) p q ↔ Similar memRel p.1 q.1 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; exact ⟨fun h t ↦ h (t, i₀), fun h r ↦ h r.1⟩
/-- Surjective-blowup invariance: for nonempty `I`, `dupMemRel memRel I` models $Z\Phi$ iff
`memRel` models $Z\Phi$. -/
theorem isZPhiModel_dupMemRel_iff {U : Type w} {memRel : U → U → Prop} (I : Type w') [Nonempty I] :
    IsZPhiModel (dupMemRel memRel I) ↔ IsZPhiModel memRel := by
  rw [← realize_zphiTheory_iff_isZPhiModel, ← realize_zphiTheory_iff_isZPhiModel]
  exact forall₂_congr fun σ _ ↦
    zphiSentence_realize_iff_of_surjective Prod.fst_surjective (fun _ _ ↦ Iff.rfl) σ
/-- For any model `memRel` of $Z\Phi$ and nonempty index type `I`, `dupMemRel memRel I` is a model
of $Z\Phi$. -/
theorem isZPhiModel_dupMemRel {U : Type w} {memRel : U → U → Prop} (I : Type w') [Nonempty I]
    (hM : IsZPhiModel memRel) : IsZPhiModel (dupMemRel memRel I) :=
  (isZPhiModel_dupMemRel_iff I).mpr hM
/-- For nonempty `I`, `p : U × I` is an `n`-th $Z\Phi$-finite ordinal in `dupMemRel memRel I` iff
`p.1` is an `n`-th $Z\Phi$-finite ordinal in `memRel`. -/
@[simp] theorem isZPhiFiniteOrdinal_dupMemRel_iff {U : Type w} {memRel : U → U → Prop} (I : Type w')
    [Nonempty I] {n : ℕ} {p : U × I} :
    IsZPhiFiniteOrdinal (dupMemRel memRel I) n p ↔ IsZPhiFiniteOrdinal memRel n p.1 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; induction n generalizing p with
  | zero => exact ⟨fun h t ↦ h (t, i₀), fun h q ↦ h q.1⟩
  | succ _ ih =>
      simp only [isZPhiFiniteOrdinal_succ_iff]
      exact ⟨fun ⟨q, hq, hmem⟩ ↦ ⟨q.1, (ih (p := q)).mp hq, fun t ↦ by simpa using hmem (t, i₀)⟩,
        fun ⟨y, hy, hmem⟩ ↦ ⟨(y, i₀), (ih (p := (y, i₀))).mpr hy, fun q ↦ by simpa using hmem q.1⟩⟩
/-- Whenever `memRel` is a model of $Z\Phi$ and `I` is nontrivial, `dupMemRel memRel I` is a model
of $Z\Phi$ admitting distinct witnesses of `IsZPhiFiniteOrdinal` at every `n : ℕ`. -/
theorem exists_distinct_isZPhiFiniteOrdinal_dupMemRel {U : Type w} {memRel : U → U → Prop}
    (I : Type w') [Nontrivial I] (hM : IsZPhiModel memRel) (n : ℕ) :
    IsZPhiModel (dupMemRel memRel I) ∧ ∃ p q : U × I, p ≠ q ∧
      IsZPhiFiniteOrdinal (dupMemRel memRel I) n p ∧
      IsZPhiFiniteOrdinal (dupMemRel memRel I) n q := by
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
  have : Nonempty I := ⟨i₁⟩
  obtain ⟨x, hx⟩ := exists_isZPhiFiniteOrdinal_of_isZPhiModel hM n
  exact ⟨isZPhiModel_dupMemRel I hM, (x, i₁), (x, i₂), fun h ↦ hne (congrArg Prod.snd h),
    (isZPhiFiniteOrdinal_dupMemRel_iff I).mpr hx, (isZPhiFiniteOrdinal_dupMemRel_iff I).mpr hx⟩

/-! ### 2. First-order syntax, semantics, and proper axioms of $\mathrm{ZFA}$ -/

/-- Bounded first-order formulas of Zermelo–Fraenkel set theory with atoms ($\mathrm{ZFA}$),
featuring primitive equality `.equal`, membership `.mem`, and the monadic set predicate `.isSet`. -/
inductive ZFABoundedFormula (α : Type u) : ℕ → Type u
  /-- Falsum (`⊥`). -/ | falsum {n : ℕ} : ZFABoundedFormula α n
  /-- Atomic equality `v₁ = v₂` between variables. -/
  | equal {n : ℕ} (v₁ v₂ : α ⊕ Fin n) : ZFABoundedFormula α n
  /-- Atomic membership `v₁ ∈ v₂` between variables. -/
  | mem {n : ℕ} (v₁ v₂ : α ⊕ Fin n) : ZFABoundedFormula α n
  /-- Monadic predicate `isSet v` asserting that `v` is a set rather than an atom. -/
  | isSet {n : ℕ} (v : α ⊕ Fin n) : ZFABoundedFormula α n
  /-- Implication `φ₁ → φ₂`. -/
  | imp {n : ℕ} (φ₁ φ₂ : ZFABoundedFormula α n) : ZFABoundedFormula α n
  /-- Universal quantification over `Fin.last n`. -/
  | all {n : ℕ} (φ : ZFABoundedFormula α (n + 1)) : ZFABoundedFormula α n
/-- First-order $\mathrm{ZFA}$ formulas with free variables in `α` and zero bound variables. -/
abbrev ZFAFormula (α : Type u) : Type u := ZFABoundedFormula α 0

namespace ZFABoundedFormula
/-- First-order semantics of `ZFABoundedFormula` in `(U, memRel, isSetPred)`. -/
def Realize {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop) {α : Type u} :
    ∀ {n : ℕ}, ZFABoundedFormula α n → (α → U) → (Fin n → U) → Prop
  | _, .falsum, _, _ => False
  | _, .equal v₁ v₂, v, xs => Sum.elim v xs v₁ = Sum.elim v xs v₂
  | _, .mem v₁ v₂, v, xs => memRel (Sum.elim v xs v₁) (Sum.elim v xs v₂)
  | _, .isSet u, v, xs => isSetPred (Sum.elim v xs u)
  | _, .imp φ₁ φ₂, v, xs => Realize memRel isSetPred φ₁ v xs → Realize memRel isSetPred φ₂ v xs
  | _, .all φ, v, xs => ∀ x : U, Realize memRel isSetPred φ v (Fin.snoc xs x)
section RealizeSimp
variable {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop) {α : Type u} {n : ℕ}
variable (φ₁ φ₂ : ZFABoundedFormula α n) (θ : ZFABoundedFormula α (n + 1))
variable (v : α → U) (xs : Fin n → U)
/-- Realization of `.falsum` in $\mathrm{ZFA}$ is `False`. -/
@[simp, grind =] theorem realize_falsum :
    (falsum : ZFABoundedFormula α n).Realize memRel isSetPred v xs ↔ False := Iff.rfl
/-- Realization of `.equal v₁ v₂` in $\mathrm{ZFA}$ is equality in `U`. -/
@[simp, grind =] theorem realize_equal (v₁ v₂ : α ⊕ Fin n) :
    (equal v₁ v₂).Realize memRel isSetPred v xs ↔ Sum.elim v xs v₁ = Sum.elim v xs v₂ := Iff.rfl
/-- Realization of `.mem v₁ v₂` in $\mathrm{ZFA}$ evaluates `memRel`. -/
@[simp, grind =] theorem realize_mem (v₁ v₂ : α ⊕ Fin n) :
    (mem v₁ v₂).Realize memRel isSetPred v xs ↔
      memRel (Sum.elim v xs v₁) (Sum.elim v xs v₂) := Iff.rfl
/-- Realization of `.isSet u` in $\mathrm{ZFA}$ evaluates `isSetPred`. -/
@[simp, grind =] theorem realize_isSet (u : α ⊕ Fin n) :
    (isSet u).Realize memRel isSetPred v xs ↔ isSetPred (Sum.elim v xs u) := Iff.rfl
/-- Realization of `.imp φ₁ φ₂` in $\mathrm{ZFA}$ is implication. -/
@[simp, grind =] theorem realize_imp :
    (φ₁.imp φ₂).Realize memRel isSetPred v xs ↔
      φ₁.Realize memRel isSetPred v xs → φ₂.Realize memRel isSetPred v xs := Iff.rfl
/-- Realization of `.all θ` in $\mathrm{ZFA}$ universally quantifies over `U`. -/
@[simp, grind =] theorem realize_all :
    θ.all.Realize memRel isSetPred v xs ↔
      ∀ x : U, θ.Realize memRel isSetPred v (Fin.snoc xs x) := Iff.rfl
end RealizeSimp
end ZFABoundedFormula

/-- Realization of a `ZFAFormula` under free-variable assignment `v : α → U`. -/
nonrec def ZFAFormula.Realize {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop)
    {α : Type u} (φ : ZFAFormula α) (v : α → U) : Prop :=
  φ.Realize memRel isSetPred v default
/-- Unfolding equation for `ZFAFormula.Realize`. -/
theorem ZFAFormula.realize_def {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop)
    {α : Type u} (φ : ZFAFormula α) (v : α → U) :
    φ.Realize memRel isSetPred v = ZFABoundedFormula.Realize memRel isSetPred φ v default := rfl

/-- Index type for the proper axioms and first-order schemas of $\mathrm{ZFA}$ (Zermelo–Fraenkel
set theory with a set of atoms, Jech *Set Theory* 2003, p. 250). -/
inductive ZFAAxiom : Type
  /-- Atoms (`¬ isSetPred a`) have no `memRel`-members. -/ | zfaAtomEmpty
  /-- Extensionality restricted to sets (`isSetPred x ∧ isSetPred y`). -/ | zfaSetExtensionality
  /-- Existence of an empty set (`isSetPred e`). -/ | zfaEmptySet
  /-- Existence of the set of all atoms. -/ | zfaAtomSet
  /-- Existence of unordered pair sets for arbitrary elements. -/ | zfaPair
  /-- Existence of the powerset consisting of all subset sets. -/ | zfaPower
  /-- Existence of the union set of any element. -/ | zfaUnion
  /-- First-order Separation schema over `ZFAFormula`. -/ | zfaSeparation
  /-- Existence of an inductive set containing an empty set. -/ | zfaInfinity
  /-- First-order Replacement schema over `ZFAFormula`. -/ | zfaReplacement
  /-- Regularity (Foundation) for `memRel`-nonempty elements. -/ | zfaRegularity
  deriving DecidableEq

/-- Semantic satisfaction of each proper $\mathrm{ZFA}$ axiom on `(U, memRel, isSetPred)`. -/
def SatisfiesZFAAxiom {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop) :
    ZFAAxiom → Prop
  | .zfaAtomEmpty => ∀ a : U, ¬ isSetPred a → ∀ t : U, ¬ memRel t a
  | .zfaSetExtensionality => ∀ x y : U, isSetPred x → isSetPred y → Similar memRel x y → x = y
  | .zfaEmptySet => ∃ e : U, isSetPred e ∧ ∀ t : U, ¬ memRel t e
  | .zfaAtomSet => ∃ aSet : U, isSetPred aSet ∧ ∀ t : U, memRel t aSet ↔ ¬ isSetPred t
  | .zfaPair => ∀ x y : U, ∃ z : U, isSetPred z ∧ ∀ t : U, memRel t z ↔ (t = x ∨ t = y)
  | .zfaPower => ∀ x : U, ∃ y : U, isSetPred y ∧
      ∀ t : U, memRel t y ↔ (isSetPred t ∧ ∀ r : U, memRel r t → memRel r x)
  | .zfaUnion => ∀ x : U, ∃ y : U, isSetPred y ∧
      ∀ z : U, memRel z y ↔ ∃ w : U, memRel z w ∧ memRel w x
  | .zfaSeparation => ∀ (k : ℕ) (φ : ZFAFormula (Fin (k + 1))) (p : Fin k → U) (z : U),
      ∃ x : U, isSetPred x ∧
        ∀ y : U, memRel y x ↔ memRel y z ∧ φ.Realize memRel isSetPred (Fin.cons y p)
  | .zfaInfinity => ∃ x : U, isSetPred x ∧
      (∃ e : U, isSetPred e ∧ (∀ t : U, ¬ memRel t e) ∧ memRel e x) ∧
      ∀ y : U, memRel y x → ∃ s : U, isSetPred s ∧ memRel s x ∧
        ∀ t : U, memRel t s ↔ (memRel t y ∨ t = y)
  | .zfaReplacement => ∀ (k : ℕ) (φ : ZFAFormula (Fin (k + 2))) (p : Fin k → U),
      (∀ x : U, ∃ y : U, φ.Realize memRel isSetPred (Fin.cons x (Fin.cons y p)) ∧
        ∀ y' : U, φ.Realize memRel isSetPred (Fin.cons x (Fin.cons y' p)) → y = y') →
      ∀ z : U, ∃ w : U, isSetPred w ∧ ∀ t : U, memRel t w ↔
        ∃ s : U, memRel s z ∧ φ.Realize memRel isSetPred (Fin.cons s (Fin.cons t p))
  | .zfaRegularity => ∀ x : U, (∃ t : U, memRel t x) →
      ∃ y : U, memRel y x ∧ ∀ t : U, ¬ (memRel t x ∧ memRel t y)

/-- `(U, memRel, isSetPred)` is a model of $\mathrm{ZFA}$ if all 11 `ZFAAxiom`s hold. -/
def IsZFAModel {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop) : Prop :=
  ∀ ax : ZFAAxiom, SatisfiesZFAAxiom memRel isSetPred ax
/-- Unfolding equation for `IsZFAModel`. -/
theorem isZFAModel_def {U : Type w} (memRel : U → U → Prop) (isSetPred : U → Prop) :
    IsZFAModel memRel isSetPred = ∀ ax : ZFAAxiom, SatisfiesZFAAxiom memRel isSetPred ax := rfl
/-- Characterization of `IsZFAModel` by satisfaction of every `ZFAAxiom`. -/
@[simp, grind =]
theorem isZFAModel_iff {U : Type w} {memRel : U → U → Prop} {isSetPred : U → Prop} :
    IsZFAModel memRel isSetPred ↔ ∀ ax : ZFAAxiom, SatisfiesZFAAxiom memRel isSetPred ax := Iff.rfl

/-! ### 3. Cumulative $\mathrm{ZFA}$ hierarchy over finite atom sets in `ZFSet.{2}` -/

/-- Pure-set kernel `ulift.{1} (V_ Ordinal.univ.{0, 1})` in `ZFSet.{2}`, forming an uncountable
Grothendieck universe inside `ambientUniv`. -/
noncomputable def pureKernel : ZFSet.{2} :=
  ZFSet.ulift.{1} (ZFSet.vonNeumann Ordinal.univ.{0, 1})
/-- Unfolding equation for `pureKernel`. -/
theorem pureKernel_def :
    pureKernel = ZFSet.ulift.{1} (ZFSet.vonNeumann Ordinal.univ.{0, 1}) := rfl

/-- Ambient Grothendieck universe `V_ Ordinal.univ.{1, 2}` in `ZFSet.{2}` hosting both `pureKernel`
and the cumulative hierarchy over finite atom sets. -/
noncomputable def ambientUniv : ZFSet.{2} := ZFSet.vonNeumann Ordinal.univ.{1, 2}
/-- Unfolding equation for `ambientUniv`. -/
theorem ambientUniv_def : ambientUniv = ZFSet.vonNeumann Ordinal.univ.{1, 2} := rfl
/-- `ambientUniv` is a Grothendieck universe in `ZFSet.{2}`. -/
instance instIsGrothendieckUniverseAmbientUniv : ZFSet.IsGrothendieckUniverse ambientUniv :=
  ZFSet.instIsGrothendieckUniverseVonNeumannUniv
/-- `pureKernel` coincides with the von Neumann stage `V_ Ordinal.univ.{0, 2}`. -/
theorem pureKernel_eq_vonNeumann : pureKernel = ZFSet.vonNeumann Ordinal.univ.{0, 2} := by
  rw [pureKernel_def, ZFSet.ulift_vonNeumann, Ordinal.lift_univ]
/-- `pureKernel` is an element of `ambientUniv`. -/
theorem pureKernel_mem_ambientUniv : pureKernel ∈ ambientUniv :=
  ZFSet.ulift_mem_vonNeumann_univ _
/-- `pureKernel` is a transitive set in `ZFSet.{2}`. -/
theorem isTransitive_pureKernel : pureKernel.IsTransitive :=
  pureKernel_eq_vonNeumann ▸ ZFSet.isTransitive_vonNeumann _
/-- `ZFSet.omega.{2}` belongs to `pureKernel`. -/
theorem omega_mem_pureKernel : ZFSet.omega.{2} ∈ pureKernel := by
  rw [pureKernel_def, ← ZFSet.ulift_omega, ZFSet.ulift_mem_ulift_iff]
  exact ZFSet.omega_mem_vonNeumann_univ
/-- `pureKernel` is a Grothendieck universe in `ZFSet.{2}`. -/
instance instIsGrothendieckUniversePureKernel : ZFSet.IsGrothendieckUniverse pureKernel := by
  rw [pureKernel_eq_vonNeumann, ← Cardinal.ord_univ.{0, 2}]
  exact Cardinal.IsInaccessible.univ.{0, 2}.isGrothendieckUniverse_vonNeumann_ord
/-- The empty set belongs to `pureKernel`. -/
theorem empty_mem_pureKernel : (∅ : ZFSet.{2}) ∈ pureKernel :=
  ZFSet.IsGrothendieckUniverse.empty_mem_of_nonempty ⟨_, omega_mem_pureKernel⟩
/-- The cardinality of `pureKernel` is strongly inaccessible. -/
theorem isInaccessible_card_pureKernel : Cardinal.IsInaccessible pureKernel.card :=
  ZFSet.IsGrothendieckUniverse.isInaccessible_card_of_omega_mem omega_mem_pureKernel
/-- `pureKernel` coincides with the hereditary cardinality stage `H_ pureKernel.card`. -/
theorem pureKernel_eq_hereditarilyLt : pureKernel = ZFSet.hereditarilyLt pureKernel.card :=
  ZFSet.IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty ⟨_, omega_mem_pureKernel⟩
/-- `pureKernel` satisfies all axioms of Zermelo–Fraenkel set theory with Choice. -/
theorem satisfiesZFC_pureKernel : ZFSet.SatisfiesZFC pureKernel :=
  ZFSet.satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem omega_mem_pureKernel
/-- `pureKernel.toSubstructure` is a transitive model of $\mathrm{ZF}$. -/
theorem isZFModelStructure_pureKernel : IsZFModelStructure pureKernel.toSubstructure :=
  isZFModelStructure_of_satisfiesZFC satisfiesZFC_pureKernel

/-- High-rank seed `{pureKernel, (i : Ordinal.{2}).toZFSet}` tagging the `i`-th atom outside the
$\mathrm{ZFA}$ universe. -/
noncomputable def zfaAtomSeed (i : ℕ) : ZFSet.{2} := {pureKernel, (i : Ordinal.{2}).toZFSet}
/-- Unfolding equation for `zfaAtomSeed`. -/
theorem zfaAtomSeed_def (i : ℕ) :
    zfaAtomSeed i = {pureKernel, (i : Ordinal.{2}).toZFSet} := rfl
/-- The `i`-th $\mathrm{ZFA}$ atom `{zfaAtomSeed i}` in `ZFSet.{2}`, whose sole ambient member lies
outside `zfaUniverse S`. -/
noncomputable def zfaAtom (i : ℕ) : ZFSet.{2} := {zfaAtomSeed i}
/-- Unfolding equation for `zfaAtom`. -/
theorem zfaAtom_def (i : ℕ) : zfaAtom i = {zfaAtomSeed i} := rfl

/-- Distinct natural-number indices yield distinct $\mathrm{ZFA}$ atoms in `ZFSet.{2}`. -/
theorem zfaAtom_injective : Function.Injective zfaAtom := by
  intro i j h
  have hmem_sing : zfaAtomSeed i ∈ zfaAtom j := h ▸ ZFSet.mem_singleton.mpr rfl
  have hmem : (i : Ordinal.{2}).toZFSet ∈ zfaAtomSeed j :=
    ZFSet.mem_singleton.mp hmem_sing ▸ ZFSet.mem_pair.mpr (Or.inr rfl)
  rcases ZFSet.mem_pair.mp hmem with hpk | heq
  · have hrank := congrArg ZFSet.rank hpk; rw [Ordinal.rank_toZFSet] at hrank
    have hom_lt : Ordinal.omega0 < pureKernel.rank := by
      simpa [ZFSet.rank_omega] using ZFSet.rank_lt_of_mem omega_mem_pureKernel
    exact ((Ordinal.natCast_lt_omega0 i).trans hom_lt).ne hrank |>.elim
  · have hord := congrArg ZFSet.rank heq
    rw [Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at hord; exact Nat.cast_inj.mp hord
/-- Equality of `zfaAtom` values reduces to equality of indices. -/
@[simp] theorem zfaAtom_inj {i j : ℕ} : zfaAtom i = zfaAtom j ↔ i = j := zfaAtom_injective.eq_iff
/-- Every `zfaAtom i` belongs to `ambientUniv`. -/
theorem zfaAtom_mem_ambientUniv (i : ℕ) : zfaAtom i ∈ ambientUniv := by
  have hi_amb : (i : Ordinal.{2}).toZFSet ∈ ambientUniv :=
    ZFSet.IsGrothendieckUniverse.isTransitive.mem_trans (ZFSet.mem_omega_iff.mpr ⟨i, rfl⟩)
      ZFSet.omega_mem_vonNeumann_univ
  exact ZFSet.IsGrothendieckUniverse.singleton_mem
    (ZFSet.IsGrothendieckUniverse.pair_mem pureKernel_mem_ambientUniv hi_amb)

/-- The finite set `{zfaAtom i | i ∈ S}` of atoms in `ZFSet.{2}` indexed by `S : Finset ℕ`. -/
noncomputable def zfaAtoms (S : Finset ℕ) : ZFSet.{2} := ZFSet.range fun k : S ↦ zfaAtom k.1
/-- Unfolding equation for `zfaAtoms`. -/
theorem zfaAtoms_def (S : Finset ℕ) : zfaAtoms S = ZFSet.range fun k : S ↦ zfaAtom k.1 := rfl
/-- Membership in `zfaAtoms S` holds if and only if the element is `zfaAtom i` for some `i ∈ S`. -/
@[simp, grind =] theorem mem_zfaAtoms_iff {S : Finset ℕ} {x : ZFSet.{2}} :
    x ∈ zfaAtoms S ↔ ∃ i ∈ S, zfaAtom i = x := by
  rw [zfaAtoms_def, ZFSet.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩⟩
/-- `zfaAtom i` belongs to `zfaAtoms S` if and only if `i ∈ S`. -/
@[grind =] theorem zfaAtom_mem_zfaAtoms_iff {S : Finset ℕ} {i : ℕ} :
    zfaAtom i ∈ zfaAtoms S ↔ i ∈ S := by simp
/-- At `S = ∅`, `zfaAtoms ∅` is the empty set `∅`. -/
@[simp] theorem zfaAtoms_empty : zfaAtoms ∅ = ∅ := by ext x; simp
/-- `zfaAtoms` is monotone with respect to `Finset` inclusion. -/
theorem zfaAtoms_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) : zfaAtoms S₁ ⊆ zfaAtoms S₂ := by
  intro x hx; obtain ⟨i, hi, rfl⟩ := mem_zfaAtoms_iff.mp hx
  exact zfaAtom_mem_zfaAtoms_iff.mpr (h hi)
/-- `zfaAtoms` commutes with `Finset` union. -/
theorem zfaAtoms_union (S₁ S₂ : Finset ℕ) : zfaAtoms (S₁ ∪ S₂) = zfaAtoms S₁ ∪ zfaAtoms S₂ := by
  ext x; simp [or_and_right, exists_or]
/-- For every `S : Finset ℕ`, `zfaAtoms S` belongs to `ambientUniv`. -/
theorem zfaAtoms_mem_ambientUniv (S : Finset ℕ) : zfaAtoms S ∈ ambientUniv := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [zfaAtoms_empty]
      exact ZFSet.IsGrothendieckUniverse.empty_mem_of_nonempty ⟨_, pureKernel_mem_ambientUniv⟩
  | @insert a s _ ih =>
      have hins : zfaAtoms (insert a s) = insert (zfaAtom a) (zfaAtoms s) := by
        ext x; simp [or_and_right, exists_or, eq_comm]
      exact hins ▸ ZFSet.IsGrothendieckUniverse.insert_mem (zfaAtom_mem_ambientUniv a) ih
/-- For every `S : Finset ℕ`, `(zfaAtoms S).card` is strictly below `ℵ₀`. -/
theorem card_zfaAtoms_lt_aleph0 (S : Finset ℕ) : (zfaAtoms S).card < Cardinal.aleph0 := by
  have hle : (zfaAtoms S).card ≤ Cardinal.lift.{2, 0} (Cardinal.mk ↥S) := by
    simpa [zfaAtoms_def] using ZFSet.lift_card_range_le.{0, 2} (f := fun k : S ↦ zfaAtom k.1)
  have hlt : Cardinal.lift.{2, 0} (Cardinal.mk ↥S) < Cardinal.aleph0 := by
    rw [← Cardinal.lift_aleph0.{2, 0}, Cardinal.lift_lt]; exact Cardinal.lt_aleph0_of_finite ↥S
  exact hle.trans_lt hlt
/-- For every `S : Finset ℕ`, `(zfaAtoms S).card` is strictly below `pureKernel.card`. -/
theorem card_zfaAtoms_lt_pureKernel_card (S : Finset ℕ) :
    (zfaAtoms S).card < pureKernel.card :=
  (card_zfaAtoms_lt_aleph0 S).trans isInaccessible_card_pureKernel.aleph0_lt

/-- Well-founded recursion predicate characterizing sets of the $\mathrm{ZFA}$ cumulative hierarchy
hereditarily of cardinality `< pureKernel.card` over the finite atom set `zfaAtoms S`. -/
def IsSmallZFASet (S : Finset ℕ) : ZFSet.{2} → Prop :=
  ZFSet.mem_wf.fix fun x rec ↦ x ∉ zfaAtoms S ∧ x.card < pureKernel.card ∧
    ∀ y : ZFSet.{2}, ∀ hy : y ∈ x, y ∈ zfaAtoms S ∨ rec y hy
/-- Unfolding equation for `IsSmallZFASet`. -/
theorem isSmallZFASet_def (S : Finset ℕ) :
    IsSmallZFASet S = ZFSet.mem_wf.fix fun x rec ↦ x ∉ zfaAtoms S ∧ x.card < pureKernel.card ∧
      ∀ y : ZFSet.{2}, ∀ hy : y ∈ x, y ∈ zfaAtoms S ∨ rec y hy := rfl
/-- Recursive characterization of `IsSmallZFASet S x`. -/
theorem isSmallZFASet_iff {S : Finset ℕ} {x : ZFSet.{2}} :
    IsSmallZFASet S x ↔ x ∉ zfaAtoms S ∧ x.card < pureKernel.card ∧
      ∀ y ∈ x, y ∈ zfaAtoms S ∨ IsSmallZFASet S y := by rw [IsSmallZFASet, WellFounded.fix_eq]

/-- The set of all $\mathrm{ZFA}$ sets over `zfaAtoms S` inside `ambientUniv`. -/
noncomputable def zfaSets (S : Finset ℕ) : ZFSet.{2} := ambientUniv.sep (IsSmallZFASet S)
/-- Unfolding equation for `zfaSets`. -/
theorem zfaSets_def (S : Finset ℕ) : zfaSets S = ambientUniv.sep (IsSmallZFASet S) := rfl
/-- The full $\mathrm{ZFA}$ universe `zfaSets S ∪ zfaAtoms S` in `ZFSet.{2}` over `S`. -/
noncomputable def zfaUniverse (S : Finset ℕ) : ZFSet.{2} := zfaSets S ∪ zfaAtoms S
/-- Unfolding equation for `zfaUniverse`. -/
theorem zfaUniverse_def (S : Finset ℕ) : zfaUniverse S = zfaSets S ∪ zfaAtoms S := rfl

private lemma mem_ambientUniv_of_isSmallZFASet {S : Finset ℕ} {x : ZFSet.{2}}
    (hx : IsSmallZFASet S x) : x ∈ ambientUniv := by
  have hamb : ambientUniv = ZFSet.hereditarilyLt ambientUniv.card :=
    ZFSet.IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty ⟨_, pureKernel_mem_ambientUniv⟩
  have hreg : ambientUniv.card.IsRegular :=
    (ZFSet.IsGrothendieckUniverse.isInaccessible_card_of_omega_mem
      ZFSet.omega_mem_vonNeumann_univ).isRegular
  have hpk_lt : pureKernel.card < ambientUniv.card :=
    ZFSet.card_lt_of_mem_hereditarilyLt (hamb ▸ pureKernel_mem_ambientUniv)
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
      obtain ⟨_, hcard, hmem⟩ := isSmallZFASet_iff.mp hx
      rw [hamb, ZFSet.mem_hereditarilyLt_iff_hereditarily hreg, ZFSet.hereditarily_iff]
      refine ⟨hcard.trans hpk_lt,
        fun y hy ↦ (ZFSet.mem_hereditarilyLt_iff_hereditarily hreg).mp (hamb ▸ ?_)⟩
      exact (hmem y hy).elim
        (fun hya ↦ ZFSet.IsGrothendieckUniverse.isTransitive.mem_trans hya
          (zfaAtoms_mem_ambientUniv S)) (ih y hy)
/-- Membership in `zfaSets S` is equivalent to `IsSmallZFASet S`. -/
theorem mem_zfaSets_iff_isSmallZFASet {S : Finset ℕ} {x : ZFSet.{2}} :
    x ∈ zfaSets S ↔ IsSmallZFASet S x := by
  rw [zfaSets_def, ZFSet.mem_sep]
  exact ⟨And.right, fun h ↦ ⟨mem_ambientUniv_of_isSmallZFASet h, h⟩⟩
/-- `zfaSets S` and `zfaAtoms S` are disjoint: no element of `zfaSets S` belongs to `zfaAtoms S`. -/
theorem notMem_zfaAtoms_of_mem_zfaSets {S : Finset ℕ} {x : ZFSet.{2}} (hx : x ∈ zfaSets S) :
    x ∉ zfaAtoms S := (isSmallZFASet_iff.mp (mem_zfaSets_iff_isSmallZFASet.mp hx)).1
/-- Membership in `zfaUniverse S` holds iff the element is in `zfaSets S` or `zfaAtoms S`. -/
theorem mem_zfaUniverse_iff {S : Finset ℕ} {x : ZFSet.{2}} :
    x ∈ zfaUniverse S ↔ x ∈ zfaSets S ∨ x ∈ zfaAtoms S := ZFSet.mem_union
/-- `pureKernel` never belongs to `zfaAtoms S`. -/
theorem pureKernel_notMem_zfaAtoms (S : Finset ℕ) : pureKernel ∉ zfaAtoms S := by
  intro h; obtain ⟨i, _, hi⟩ := mem_zfaAtoms_iff.mp h
  have hseed : zfaAtomSeed i ∈ pureKernel := hi ▸ ZFSet.mem_singleton.mpr rfl
  exact ZFSet.mem_irrefl pureKernel
    (isTransitive_pureKernel.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hseed)
/-- For every `i : ℕ` and `S : Finset ℕ`, `zfaAtomSeed i` lies outside `zfaUniverse S`. -/
theorem zfaAtomSeed_notMem_zfaUniverse (S : Finset ℕ) (i : ℕ) :
    zfaAtomSeed i ∉ zfaUniverse S := by
  intro h; have hpk_seed : pureKernel ∈ zfaAtomSeed i := ZFSet.mem_pair.mpr (Or.inl rfl)
  rcases mem_zfaUniverse_iff.mp h with hs | ha
  · obtain ⟨_, _, hmem⟩ := isSmallZFASet_iff.mp (mem_zfaSets_iff_isSmallZFASet.mp hs)
    exact (hmem pureKernel hpk_seed).elim (pureKernel_notMem_zfaAtoms S)
      (fun hpks ↦ lt_irrefl _ (isSmallZFASet_iff.mp hpks).2.1)
  · obtain ⟨j, _, hj⟩ := mem_zfaAtoms_iff.mp ha
    have hpk_j : pureKernel ∈ zfaAtom j := hj.symm ▸ hpk_seed
    have hpk_eq : pureKernel = zfaAtomSeed j := ZFSet.mem_singleton.mp hpk_j
    have hpk_in : pureKernel ∈ zfaAtomSeed j := ZFSet.mem_pair.mpr (Or.inl rfl)
    rw [← hpk_eq] at hpk_in; exact ZFSet.mem_irrefl pureKernel hpk_in
/-- Every atom `a ∈ zfaAtoms S` has zero members in `zfaUniverse S`. -/
theorem notMem_of_mem_zfaAtoms {S : Finset ℕ} {a : ZFSet.{2}} (ha : a ∈ zfaAtoms S)
    {u : ZFSet.{2}} (hu : u ∈ zfaUniverse S) : u ∉ a := by
  obtain ⟨i, _, rfl⟩ := mem_zfaAtoms_iff.mp ha
  exact fun hua ↦ zfaAtomSeed_notMem_zfaUniverse S i (ZFSet.mem_singleton.mp hua ▸ hu)
/-- Any subset `z ⊆ zfaUniverse S` automatically lies outside `zfaAtoms S`. -/
theorem notMem_zfaAtoms_of_subset_zfaUniverse {S : Finset ℕ} {z : ZFSet.{2}}
    (hz : z ⊆ zfaUniverse S) : z ∉ zfaAtoms S := by
  intro hza; obtain ⟨i, _, rfl⟩ := mem_zfaAtoms_iff.mp hza
  exact zfaAtomSeed_notMem_zfaUniverse S i (hz (ZFSet.mem_singleton.mpr rfl))
/-- Master criterion: `z ∈ zfaSets S ↔ z ⊆ zfaUniverse S ∧ z.card < pureKernel.card`. -/
@[simp, grind =] theorem mem_zfaSets_iff {S : Finset ℕ} {z : ZFSet.{2}} :
    z ∈ zfaSets S ↔ z ⊆ zfaUniverse S ∧ z.card < pureKernel.card := by
  rw [mem_zfaSets_iff_isSmallZFASet, isSmallZFASet_iff]
  refine ⟨fun ⟨_, hcard, hmem⟩ ↦ ⟨fun y hy ↦ ?_, hcard⟩,
    fun ⟨hsub, hcard⟩ ↦ ⟨notMem_zfaAtoms_of_subset_zfaUniverse hsub, hcard, fun y hy ↦ ?_⟩⟩
  · exact (hmem y hy).elim (fun hya ↦ mem_zfaUniverse_iff.mpr (Or.inr hya))
      (fun hys ↦ mem_zfaUniverse_iff.mpr (Or.inl (mem_zfaSets_iff_isSmallZFASet.mpr hys)))
  · exact (mem_zfaUniverse_iff.mp (hsub hy)).elim
      (fun hys ↦ Or.inr (mem_zfaSets_iff_isSmallZFASet.mp hys)) Or.inl

private lemma mem_zfaSets_of_subset {S : Finset ℕ} {x y : ZFSet.{2}}
    (hxy : x ⊆ y) (hy : y ∈ zfaSets S) : x ∈ zfaSets S :=
  mem_zfaSets_iff.mpr ⟨fun _ h ↦ (mem_zfaSets_iff.mp hy).1 (hxy h),
    (ZFSet.card_mono hxy).trans_lt (mem_zfaSets_iff.mp hy).2⟩
private lemma union_mem_zfaSets {S : Finset ℕ} {x y : ZFSet.{2}}
    (hx : x ∈ zfaSets S) (hy : y ∈ zfaSets S) : x ∪ y ∈ zfaSets S :=
  mem_zfaSets_iff.mpr
    ⟨fun _ h ↦ (ZFSet.mem_union.mp h).elim (fun h₁ ↦ (mem_zfaSets_iff.mp hx).1 h₁)
      (fun h₂ ↦ (mem_zfaSets_iff.mp hy).1 h₂),
      ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt
        isInaccessible_card_pureKernel.aleph0_lt.le
        (mem_zfaSets_iff.mp hx).2 (mem_zfaSets_iff.mp hy).2)⟩
private lemma inter_mem_zfaSets_of_subset_zfaUniverse {S : Finset ℕ} {A x : ZFSet.{2}}
    (hA : A ⊆ zfaUniverse S) (hx : x ∈ A) : x ∩ A ∈ zfaSets S := by
  refine mem_zfaSets_iff.mpr ⟨fun _ h ↦ hA (ZFSet.mem_inter.mp h).2, ?_⟩
  rcases mem_zfaUniverse_iff.mp (hA hx) with hxs | hxa
  · exact (ZFSet.card_mono fun _ h ↦ (ZFSet.mem_inter.mp h).1).trans_lt (mem_zfaSets_iff.mp hxs).2
  · have hemp : x ∩ A = ∅ := by
      ext u; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false, not_and]
      exact fun hux huA ↦ notMem_of_mem_zfaAtoms hxa (hA huA) hux
    rw [hemp, ZFSet.card_empty]; exact isInaccessible_card_pureKernel.pos
private lemma iUnion_shrink_mem_zfaSets {S : Finset ℕ} {I : ZFSet.{2}}
    (hI : I.card < pureKernel.card) (F : Shrink.{2} I → ZFSet.{2})
    (hF : ∀ s, F s ∈ zfaSets S) : (⋃ s : Shrink.{2} I, F s) ∈ zfaSets S := by
  refine mem_zfaSets_iff.mpr ⟨fun z hz ↦ ?_, ?_⟩
  · obtain ⟨s, hs⟩ := ZFSet.mem_iUnion.mp hz; exact (mem_zfaSets_iff.mp (hF s)).1 hs
  · refine (Cardinal.lift_id _ ▸ ZFSet.lift_card_iUnion_le_sum_card.{2, 2}).trans_lt ?_
    exact Cardinal.sum_lt_of_isRegular isInaccessible_card_pureKernel.isRegular hI
      fun s ↦ (mem_zfaSets_iff.mp (hF s)).2

/-- For every `S : Finset ℕ`, the atom set `zfaAtoms S` belongs to `zfaSets S`. -/
theorem zfaAtoms_mem_zfaSets (S : Finset ℕ) : zfaAtoms S ∈ zfaSets S :=
  mem_zfaSets_iff.mpr ⟨fun _ h ↦ ZFSet.mem_union.mpr (Or.inr h),
    card_zfaAtoms_lt_pureKernel_card S⟩
/-- `zfaSets` is monotone with respect to `Finset` inclusion. -/
theorem zfaSets_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) : zfaSets S₁ ⊆ zfaSets S₂ := by
  intro x hx; induction x using ZFSet.mem_wf.induction with
  | h x ih =>
      obtain ⟨hsub, hcard⟩ := mem_zfaSets_iff.mp hx
      refine mem_zfaSets_iff.mpr ⟨fun y hy ↦ ?_, hcard⟩
      exact (mem_zfaUniverse_iff.mp (hsub hy)).elim
        (fun hys ↦ mem_zfaUniverse_iff.mpr (Or.inl (ih y hy hys)))
        (fun hya ↦ mem_zfaUniverse_iff.mpr (Or.inr (zfaAtoms_mono h hya)))
/-- `zfaUniverse` is monotone with respect to `Finset` inclusion. -/
theorem zfaUniverse_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) : zfaUniverse S₁ ⊆ zfaUniverse S₂ :=
  fun _ hx ↦ (ZFSet.mem_union.mp hx).elim
    (fun hs ↦ ZFSet.mem_union.mpr (Or.inl (zfaSets_mono h hs)))
    (fun ha ↦ ZFSet.mem_union.mpr (Or.inr (zfaAtoms_mono h ha)))
/-- Every element of `pureKernel` is disjoint from `zfaAtoms S`. -/
theorem notMem_zfaAtoms_of_mem_pureKernel {S : Finset ℕ} {x : ZFSet.{2}} (hx : x ∈ pureKernel) :
    x ∉ zfaAtoms S := by
  intro hxa; obtain ⟨i, _, rfl⟩ := mem_zfaAtoms_iff.mp hxa
  have hseed : zfaAtomSeed i ∈ pureKernel :=
    isTransitive_pureKernel.mem_trans (ZFSet.mem_singleton.mpr rfl) hx
  exact ZFSet.mem_irrefl pureKernel
    (isTransitive_pureKernel.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hseed)
/-- The empty set never belongs to `zfaAtoms S`. -/
theorem empty_notMem_zfaAtoms (S : Finset ℕ) : (∅ : ZFSet.{2}) ∉ zfaAtoms S :=
  notMem_zfaAtoms_of_mem_pureKernel empty_mem_pureKernel
/-- The empty set belongs to `zfaSets S` for every `S : Finset ℕ`. -/
theorem empty_mem_zfaSets (S : Finset ℕ) : (∅ : ZFSet.{2}) ∈ zfaSets S :=
  mem_zfaSets_iff.mpr ⟨ZFSet.empty_subset _, by simp [isInaccessible_card_pureKernel.pos]⟩
/-- `pureKernel` is contained in `zfaSets S` for every `S : Finset ℕ`. -/
theorem pureKernel_subset_zfaSets (S : Finset ℕ) : pureKernel ⊆ zfaSets S := by
  intro x hx; induction x using ZFSet.mem_wf.induction with
  | h x ih =>
      refine mem_zfaSets_iff.mpr ⟨fun y hy ↦ mem_zfaUniverse_iff.mpr
        (Or.inl (ih y hy (isTransitive_pureKernel.mem_trans hy hx))),
        ZFSet.card_lt_of_mem_hereditarilyLt (pureKernel_eq_hereditarilyLt ▸ hx)⟩
/-- `pureKernel` equals the set of all `x ∈ zfaSets S` whose transitive closure contains no atoms
from `zfaAtoms S`. -/
theorem sep_transitiveClosure_disjoint_zfaAtoms_eq_pureKernel (S : Finset ℕ) :
    (zfaSets S).sep (fun x ↦ ∀ z ∈ x.transitiveClosure, z ∉ zfaAtoms S) = pureKernel := by
  ext x; rw [ZFSet.mem_sep]
  refine ⟨?_, fun hx ↦ ⟨pureKernel_subset_zfaSets S hx, fun z hz ↦ ?_⟩⟩
  · rw [pureKernel_eq_hereditarilyLt,
      ZFSet.mem_hereditarilyLt_iff_hereditarily isInaccessible_card_pureKernel.isRegular]
    induction x using ZFSet.mem_wf.induction with
    | h x ih =>
        rintro ⟨hxs, htc⟩; obtain ⟨hsub, hcard⟩ := mem_zfaSets_iff.mp hxs
        rw [ZFSet.hereditarily_iff]
        refine ⟨hcard, fun y hy ↦ ih y hy ⟨?_,
          fun z hz ↦ htc z (ZFSet.transitiveClosure_subset_of_mem hy hz)⟩⟩
        exact (mem_zfaUniverse_iff.mp (hsub hy)).resolve_right
          (htc y (ZFSet.mem_transitiveClosure_of_mem hy))
  · have hsub : x.transitiveClosure ⊆ pureKernel :=
      (ZFSet.transitiveClosure_subset_iff isTransitive_pureKernel).mpr
        (isTransitive_pureKernel.subset_of_mem hx)
    exact notMem_zfaAtoms_of_mem_pureKernel (hsub hz)
/-- Over `S = ∅`, `zfaSets ∅` coincides with `pureKernel`. -/
@[simp] theorem zfaSets_empty : zfaSets ∅ = pureKernel := by
  rw [← sep_transitiveClosure_disjoint_zfaAtoms_eq_pureKernel ∅]; ext x; simp

/-- For every `S : Finset ℕ`, `(zfaUniverse S).toSubstructure` with set predicate
`fun x ↦ x.1 ∈ zfaSets S` is a genuine model of first-order $\mathrm{ZFA}$ in `ZFSet.{2}`. -/
theorem isZFAModel_zfaUniverse (S : Finset ℕ) :
    IsZFAModel (structMemRel (zfaUniverse S).toSubstructure) (fun x ↦ x.1 ∈ zfaSets S) := by
  have hκ := isInaccessible_card_pureKernel
  have hnot_set_iff : ∀ u : (zfaUniverse S).toSubstructure,
      ¬ u.1 ∈ zfaSets S ↔ u.1 ∈ zfaAtoms S := fun u ↦
    ⟨fun hn ↦ (mem_zfaUniverse_iff.mp u.2).resolve_left hn,
      fun ha hs ↦ notMem_zfaAtoms_of_mem_zfaSets hs ha⟩
  intro ax; cases ax with
  | zfaAtomEmpty => exact fun a ha t ↦ notMem_of_mem_zfaAtoms ((hnot_set_iff a).mp ha) t.2
  | zfaSetExtensionality =>
      intro x y hx hy hsim; apply Subtype.ext; ext z
      exact ⟨fun hz ↦ (hsim ⟨z, (mem_zfaSets_iff.mp hx).1 hz⟩).mp hz,
        fun hz ↦ (hsim ⟨z, (mem_zfaSets_iff.mp hy).1 hz⟩).mpr hz⟩
  | zfaEmptySet =>
      have he := empty_mem_zfaSets S
      exact ⟨⟨∅, mem_zfaUniverse_iff.mpr (Or.inl he)⟩, he, fun t ↦ ZFSet.notMem_empty t.1⟩
  | zfaAtomSet =>
      have ha := zfaAtoms_mem_zfaSets S
      exact ⟨⟨zfaAtoms S, mem_zfaUniverse_iff.mpr (Or.inl ha)⟩, ha, fun t ↦ (hnot_set_iff t).symm⟩
  | zfaPair =>
      intro x y
      have hsub : ({x.1, y.1} : ZFSet.{2}) ⊆ zfaUniverse S := fun z hz ↦
        (ZFSet.mem_pair.mp hz).elim (fun h ↦ h ▸ x.2) (fun h ↦ h ▸ y.2)
      have hcard : ({x.1, y.1} : ZFSet.{2}).card < pureKernel.card := by
        refine (ZFSet.card_insert_le.trans ?_).trans_lt hκ.aleph0_lt
        rw [ZFSet.card_singleton, one_add_one_eq_two]
        exact (Cardinal.natCast_lt_aleph0 (n := 2)).le
      have hz_set : ({x.1, y.1} : ZFSet.{2}) ∈ zfaSets S := mem_zfaSets_iff.mpr ⟨hsub, hcard⟩
      exact ⟨⟨{x.1, y.1}, mem_zfaUniverse_iff.mpr (Or.inl hz_set)⟩, hz_set,
        fun t ↦ ZFSet.mem_pair.trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  | zfaPower =>
      intro x; let xVis := x.1 ∩ zfaUniverse S
      have hxVis : xVis ∈ zfaSets S := inter_mem_zfaSets_of_subset_zfaUniverse (fun _ h ↦ h) x.2
      have hsub : xVis.powerset ⊆ zfaUniverse S := fun t ht ↦
        mem_zfaUniverse_iff.mpr (Or.inl (mem_zfaSets_of_subset (ZFSet.mem_powerset.mp ht) hxVis))
      have hy_set : xVis.powerset ∈ zfaSets S := mem_zfaSets_iff.mpr
        ⟨hsub, ZFSet.card_powerset xVis ▸
          hκ.isStrongLimit.isStrongPrelimit (mem_zfaSets_iff.mp hxVis).2⟩
      refine ⟨⟨xVis.powerset, mem_zfaUniverse_iff.mpr (Or.inl hy_set)⟩, hy_set, fun t ↦ ?_⟩
      rw [structMemRel_substructure, ZFSet.mem_powerset]
      exact ⟨fun ht ↦ ⟨mem_zfaSets_of_subset ht hxVis,
          fun r hrt ↦ (ZFSet.mem_inter.mp (ht hrt)).1⟩,
        fun ⟨ht_set, hr⟩ u hut ↦ let huU := (mem_zfaSets_iff.mp ht_set).1 hut
          ZFSet.mem_inter.mpr ⟨hr ⟨u, huU⟩ hut, huU⟩⟩
  | zfaUnion =>
      intro x; let xVis := x.1 ∩ zfaUniverse S
      have hxVis : xVis ∈ zfaSets S := inter_mem_zfaSets_of_subset_zfaUniverse (fun _ h ↦ h) x.2
      let ySet : ZFSet.{2} :=
        ⋃ s : Shrink.{2} xVis, ((equivShrink.{2} xVis).symm s).1 ∩ zfaUniverse S
      have hy_set : ySet ∈ zfaSets S := iUnion_shrink_mem_zfaSets (mem_zfaSets_iff.mp hxVis).2 _
        fun s ↦ inter_mem_zfaSets_of_subset_zfaUniverse (fun _ h ↦ h)
          (ZFSet.mem_inter.mp ((equivShrink.{2} xVis).symm s).2).2
      refine ⟨⟨ySet, mem_zfaUniverse_iff.mpr (Or.inl hy_set)⟩, hy_set, fun z ↦ ?_⟩
      simp only [ySet, structMemRel_substructure, ZFSet.mem_iUnion, ZFSet.mem_inter]
      exact ⟨fun ⟨s, hzw, _⟩ ↦ let w := (equivShrink.{2} xVis).symm s
          ⟨⟨w.1, (ZFSet.mem_inter.mp w.2).2⟩, hzw, (ZFSet.mem_inter.mp w.2).1⟩,
        fun ⟨w, hzw, hwx⟩ ↦
          ⟨equivShrink.{2} xVis ⟨w.1, ZFSet.mem_inter.mpr ⟨hwx, w.2⟩⟩, by simpa using hzw, z.2⟩⟩
  | zfaSeparation =>
      intro k φ p z
      have hzVis : z.1 ∩ zfaUniverse S ∈ zfaSets S :=
        inter_mem_zfaSets_of_subset_zfaUniverse (fun _ h ↦ h) z.2
      let xSet := (z.1 ∩ zfaUniverse S).sep fun y ↦ ∃ hy : y ∈ zfaUniverse S,
        φ.Realize (structMemRel (zfaUniverse S).toSubstructure)
          (fun u ↦ u.1 ∈ zfaSets S) (Fin.cons ⟨y, hy⟩ p)
      have hx_set : xSet ∈ zfaSets S := mem_zfaSets_of_subset ZFSet.sep_subset hzVis
      refine ⟨⟨xSet, mem_zfaUniverse_iff.mpr (Or.inl hx_set)⟩, hx_set, fun y ↦ ?_⟩
      simp only [xSet, structMemRel_substructure, ZFSet.mem_sep, ZFSet.mem_inter]
      exact ⟨fun ⟨⟨hyz, _⟩, _, hφ⟩ ↦ ⟨hyz, hφ⟩, fun ⟨hyz, hφ⟩ ↦ ⟨⟨hyz, y.2⟩, y.2, hφ⟩⟩
  | zfaInfinity =>
      have hom_set : ZFSet.omega.{2} ∈ zfaSets S := pureKernel_subset_zfaSets S omega_mem_pureKernel
      have hem_set : (∅ : ZFSet.{2}) ∈ zfaSets S := empty_mem_zfaSets S
      refine ⟨⟨ZFSet.omega.{2}, mem_zfaUniverse_iff.mpr (Or.inl hom_set)⟩, hom_set,
        ⟨⟨∅, mem_zfaUniverse_iff.mpr (Or.inl hem_set)⟩, hem_set,
          fun t ↦ ZFSet.notMem_empty t.1, ZFSet.omega_zero⟩, fun y hy ↦ ?_⟩
      have hs_om : insert y.1 y.1 ∈ ZFSet.omega.{2} := ZFSet.omega_succ hy
      have hs_set : insert y.1 y.1 ∈ zfaSets S :=
        pureKernel_subset_zfaSets S (isTransitive_pureKernel.mem_trans hs_om omega_mem_pureKernel)
      refine ⟨⟨insert y.1 y.1, mem_zfaUniverse_iff.mpr (Or.inl hs_set)⟩, hs_set, hs_om, fun t ↦ ?_⟩
      rw [structMemRel_substructure, ZFSet.mem_insert_iff, or_comm]
      exact or_congr_right Subtype.ext_iff.symm
  | zfaReplacement =>
      intro k φ p huniq z; let zVis := z.1 ∩ zfaUniverse S
      have hzVis : zVis ∈ zfaSets S := inter_mem_zfaSets_of_subset_zfaUniverse (fun _ h ↦ h) z.2
      let f : Shrink.{2} zVis → ZFSet.{2} := fun r ↦
        let s := (equivShrink.{2} zVis).symm r
        (Classical.choose (huniq ⟨s.1, (ZFSet.mem_inter.mp s.2).2⟩)).1
      let wSet : ZFSet.{2} := ZFSet.range f
      have hw_sub : wSet ⊆ zfaUniverse S := fun t ht ↦ by
        obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp ht
        exact (Classical.choose (huniq ⟨((equivShrink.{2} zVis).symm r).1,
          (ZFSet.mem_inter.mp ((equivShrink.{2} zVis).symm r).2).2⟩)).2
      have hw_card : wSet.card < pureKernel.card := by
        have hle : wSet.card ≤ Cardinal.mk (Shrink.{2} zVis) := by
          simpa [wSet] using ZFSet.lift_card_range_le.{2, 2} (f := f)
        exact hle.trans_lt (mem_zfaSets_iff.mp hzVis).2
      have hw_set : wSet ∈ zfaSets S := mem_zfaSets_iff.mpr ⟨hw_sub, hw_card⟩
      refine ⟨⟨wSet, mem_zfaUniverse_iff.mpr (Or.inl hw_set)⟩, hw_set, fun t ↦ ?_⟩
      simp only [wSet, structMemRel_substructure, ZFSet.mem_range]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨s, hsz, hφ⟩ ↦ ?_⟩
      · let s := (equivShrink.{2} zVis).symm r
        let sU : (zfaUniverse S).toSubstructure := ⟨s.1, (ZFSet.mem_inter.mp s.2).2⟩
        have hteq : Classical.choose (huniq sU) = t := Subtype.ext hr
        exact ⟨sU, (ZFSet.mem_inter.mp s.2).1, hteq ▸ (Classical.choose_spec (huniq sU)).1⟩
      · refine ⟨equivShrink.{2} zVis ⟨s.1, ZFSet.mem_inter.mpr ⟨hsz, s.2⟩⟩, ?_⟩
        dsimp only [f]; rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val ((Classical.choose_spec (huniq s)).2 t hφ)
  | zfaRegularity =>
      rintro x ⟨t₀, ht₀⟩
      let A : Set ZFSet.{2} := {y : ZFSet.{2} | y ∈ x.1 ∧ y ∈ zfaUniverse S}
      have hA : A.Nonempty := ⟨t₀.1, ht₀, t₀.2⟩; have hm := ZFSet.mem_wf.min_mem A hA
      exact ⟨⟨ZFSet.mem_wf.min A hA, hm.2⟩, hm.1,
        fun t ⟨htx, htm⟩ ↦ ZFSet.mem_wf.not_lt_min A ⟨htx, t.2⟩ htm⟩
/-- On sets (`x.1 ∈ zfaSets S` and `y.1 ∈ zfaSets S`), `Similar` in `(zfaUniverse S).toSubstructure`
is equivalent to equality `x = y`. -/
theorem similar_zfaUniverse_iff_eq_of_mem_zfaSets {S : Finset ℕ}
    {x y : (zfaUniverse S).toSubstructure} (hx : x.1 ∈ zfaSets S) (hy : y.1 ∈ zfaSets S) :
    Similar (structMemRel (zfaUniverse S).toSubstructure) x y ↔ x = y :=
  ⟨(isZFAModel_zfaUniverse S) .zfaSetExtensionality x y hx hy, fun h ↦ h ▸ similar_refl x⟩
/-- Distinct atoms `i ≠ j` in `S` are `Similar` in `(zfaUniverse S).toSubstructure` while
unequal. -/
theorem similar_zfaUniverse_atoms_and_ne {S : Finset ℕ} {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    let a₁ : (zfaUniverse S).toSubstructure :=
      ⟨zfaAtom i, mem_zfaUniverse_iff.mpr (Or.inr (zfaAtom_mem_zfaAtoms_iff.mpr hi))⟩
    let a₂ : (zfaUniverse S).toSubstructure :=
      ⟨zfaAtom j, mem_zfaUniverse_iff.mpr (Or.inr (zfaAtom_mem_zfaAtoms_iff.mpr hj))⟩
    Similar (structMemRel (zfaUniverse S).toSubstructure) a₁ a₂ ∧ a₁ ≠ a₂ := by
  refine ⟨fun t ↦ ?_, fun h ↦ hij (zfaAtom_injective (congrArg Subtype.val h))⟩
  exact ⟨fun hm ↦ (notMem_of_mem_zfaAtoms (zfaAtom_mem_zfaAtoms_iff.mpr hi) t.2 hm).elim,
    fun hm ↦ (notMem_of_mem_zfaAtoms (zfaAtom_mem_zfaAtoms_iff.mpr hj) t.2 hm).elim⟩

/-! ### 4. Unified non-transitive $Z\Phi$-models: atom-dropping and quasi-set macro/micro-atoms -/

/-- Unified universe `zfaSets (S_M ∪ S_m) ∪ zfaAtoms S_M` retaining macro-atoms `S_M` while
dropping micro-atoms `S_m` from the $\mathrm{ZFA}$ universe over `S_M ∪ S_m`. -/
noncomputable def quasiSetUniverse (S_M S_m : Finset ℕ) : ZFSet.{2} :=
  zfaSets (S_M ∪ S_m) ∪ zfaAtoms S_M
/-- Unfolding equation for `quasiSetUniverse`. -/
theorem quasiSetUniverse_def (S_M S_m : Finset ℕ) :
    quasiSetUniverse S_M S_m = zfaSets (S_M ∪ S_m) ∪ zfaAtoms S_M := rfl
/-- At `S_M = ∅`, `quasiSetUniverse ∅ S` reduces to the atom-dropped universe `zfaSets S`. -/
@[simp, grind =] theorem quasiSetUniverse_empty_left (S : Finset ℕ) :
    quasiSetUniverse ∅ S = zfaSets S := by ext x; simp [quasiSetUniverse_def]
/-- At `S_m = ∅`, `quasiSetUniverse S ∅` reduces to `zfaUniverse S`. -/
@[simp, grind =] theorem quasiSetUniverse_empty_right (S : Finset ℕ) :
    quasiSetUniverse S ∅ = zfaUniverse S := by ext x; simp [quasiSetUniverse_def, zfaUniverse_def]
/-- `quasiSetUniverse S_M S_m` is always a subset of `zfaUniverse (S_M ∪ S_m)`. -/
theorem quasiSetUniverse_subset_zfaUniverse (S_M S_m : Finset ℕ) :
    quasiSetUniverse S_M S_m ⊆ zfaUniverse (S_M ∪ S_m) :=
  fun _ hx ↦ (ZFSet.mem_union.mp hx).elim (fun hs ↦ ZFSet.mem_union.mpr (Or.inl hs))
    (fun ha ↦ ZFSet.mem_union.mpr (Or.inr (zfaAtoms_mono Finset.subset_union_left ha)))

private lemma mem_zfaUniverse_iff_mem_quasiSetUniverse_or_micro {S_M S_m : Finset ℕ}
    {y : ZFSet.{2}} :
    y ∈ zfaUniverse (S_M ∪ S_m) ↔ y ∈ quasiSetUniverse S_M S_m ∨ y ∈ zfaAtoms S_m := by
  rw [zfaUniverse_def, quasiSetUniverse_def, zfaAtoms_union, ZFSet.mem_union, ZFSet.mem_union,
    ZFSet.mem_union, or_assoc]
private lemma notMem_micro_of_mem_quasiSetUniverse {S_M S_m : Finset ℕ}
    (hdisj : Disjoint S_M S_m) {y : ZFSet.{2}} (hy : y ∈ quasiSetUniverse S_M S_m) :
    y ∉ zfaAtoms S_m := by
  intro hym; rcases ZFSet.mem_union.mp hy with hys | hyM
  · exact notMem_zfaAtoms_of_mem_zfaSets hys (zfaAtoms_mono Finset.subset_union_right hym)
  · obtain ⟨i, hiM, rfl⟩ := mem_zfaAtoms_iff.mp hyM
    exact Finset.disjoint_left.mp hdisj hiM (zfaAtom_mem_zfaAtoms_iff.mp hym)
private noncomputable def quasiSimClass (S_M S_m : Finset ℕ) (A : ZFSet.{2}) : ZFSet.{2} :=
  (zfaAtoms S_M).sep (fun _ ↦ A = ∅) ∪
    @ZFSet.image (fun C ↦ A ∪ C) (Classical.allZFSetDefinable _) (zfaAtoms S_m).powerset
private lemma mem_quasiSimClass_iff_and_mem_zfaSets {S_M S_m : Finset ℕ}
    (hdisj : Disjoint S_M S_m) {A : ZFSet.{2}} (hAQ : A ⊆ quasiSetUniverse S_M S_m)
    (hAcard : A.card < pureKernel.card) :
    quasiSimClass S_M S_m A ∈ zfaSets (S_M ∪ S_m) ∧
      ∀ z : ZFSet.{2}, z ∈ quasiSimClass S_M S_m A ↔
        z ∈ quasiSetUniverse S_M S_m ∧ z ∩ quasiSetUniverse S_M S_m = A := by
  have hκ := isInaccessible_card_pureKernel
  have hmem_iff : ∀ z : ZFSet.{2}, z ∈ quasiSimClass S_M S_m A ↔
      z ∈ quasiSetUniverse S_M S_m ∧ z ∩ quasiSetUniverse S_M S_m = A := by
    intro z; simp only [quasiSimClass, ZFSet.mem_union, ZFSet.mem_sep,
      @ZFSet.mem_image _ (Classical.allZFSetDefinable _)]
    refine ⟨?_, ?_⟩
    · rintro (⟨hzM, rfl⟩ | ⟨C, hC, rfl⟩)
      · refine ⟨ZFSet.mem_union.mpr (Or.inr hzM), ?_⟩
        ext u; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false, not_and]
        exact fun huz huQ ↦ notMem_of_mem_zfaAtoms
          (zfaAtoms_mono Finset.subset_union_left hzM)
          (quasiSetUniverse_subset_zfaUniverse S_M S_m huQ) huz
      · have hC_sub : C ⊆ zfaAtoms S_m := ZFSet.mem_powerset.mp hC
        have hA_set : A ∈ zfaSets (S_M ∪ S_m) := mem_zfaSets_iff.mpr
          ⟨fun _ h ↦ quasiSetUniverse_subset_zfaUniverse S_M S_m (hAQ h), hAcard⟩
        have hC_set : C ∈ zfaSets (S_M ∪ S_m) := mem_zfaSets_of_subset
          (fun _ h ↦ zfaAtoms_mono Finset.subset_union_right (hC_sub h)) (zfaAtoms_mem_zfaSets _)
        refine ⟨ZFSet.mem_union.mpr (Or.inl (union_mem_zfaSets hA_set hC_set)), ?_⟩
        ext u; simp only [ZFSet.mem_inter, ZFSet.mem_union]
        exact ⟨fun ⟨huAC, huQ⟩ ↦ huAC.resolve_right fun huC ↦
            notMem_micro_of_mem_quasiSetUniverse hdisj huQ (hC_sub huC),
          fun huA ↦ ⟨Or.inl huA, hAQ huA⟩⟩
    · rintro ⟨hzQ, hzA⟩; rcases ZFSet.mem_union.mp hzQ with hzs | hzM
      · refine Or.inr ⟨z ∩ zfaAtoms S_m,
          ZFSet.mem_powerset.mpr (fun _ h ↦ (ZFSet.mem_inter.mp h).2), ?_⟩
        rw [← hzA]; ext u; simp only [ZFSet.mem_union, ZFSet.mem_inter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun huz ↦ ?_⟩
        rcases mem_zfaUniverse_iff_mem_quasiSetUniverse_or_micro.mp
            ((mem_zfaSets_iff.mp hzs).1 huz) with huQ | hum
        · exact Or.inl ⟨huz, huQ⟩
        · exact Or.inr ⟨huz, hum⟩
      · have hz0 : z ∩ quasiSetUniverse S_M S_m = ∅ := by
          ext u; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false, not_and]
          exact fun huz huQ ↦ notMem_of_mem_zfaAtoms
            (zfaAtoms_mono Finset.subset_union_left hzM)
            (quasiSetUniverse_subset_zfaUniverse S_M S_m huQ) huz
        exact Or.inl ⟨hzM, hzA.symm.trans hz0⟩
  have hsub : quasiSimClass S_M S_m A ⊆ zfaUniverse (S_M ∪ S_m) := fun z hz ↦
    quasiSetUniverse_subset_zfaUniverse S_M S_m ((hmem_iff z).mp hz).1
  have hcard : (quasiSimClass S_M S_m A).card < pureKernel.card := by
    dsimp only [quasiSimClass]
    refine ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
      ((ZFSet.card_mono ZFSet.sep_subset).trans_lt (card_zfaAtoms_lt_pureKernel_card S_M)) ?_)
    refine (@ZFSet.card_image_le _ _ (Classical.allZFSetDefinable _)).trans_lt ?_
    rw [ZFSet.card_powerset]
    exact hκ.isStrongLimit.isStrongPrelimit (card_zfaAtoms_lt_pureKernel_card S_m)
  exact ⟨mem_zfaSets_iff.mpr ⟨hsub, hcard⟩, hmem_iff⟩
private noncomputable def quasiNat (S_M S_m : Finset ℕ) : ℕ → ZFSet.{2}
  | 0 => ∅
  | n + 1 => quasiNat S_M S_m n ∪ quasiSimClass S_M S_m (quasiNat S_M S_m n)
private lemma quasiNat_mem_zfaSets_and_subset {S_M S_m : Finset ℕ} (hdisj : Disjoint S_M S_m) :
    ∀ n : ℕ, quasiNat S_M S_m n ∈ zfaSets (S_M ∪ S_m) ∧
      quasiNat S_M S_m n ⊆ quasiSetUniverse S_M S_m
  | 0 => ⟨empty_mem_zfaSets _, ZFSet.empty_subset _⟩
  | n + 1 => by
      obtain ⟨hns, hnsub⟩ := quasiNat_mem_zfaSets_and_subset hdisj n
      obtain ⟨hsim_s, hsim_iff⟩ := mem_quasiSimClass_iff_and_mem_zfaSets hdisj hnsub
        (mem_zfaSets_iff.mp hns).2
      exact ⟨union_mem_zfaSets hns hsim_s, fun z hz ↦ (ZFSet.mem_union.mp hz).elim
        (fun h ↦ hnsub h) (fun h ↦ ((hsim_iff z).mp h).1)⟩

/-- Unified model theorem: for any disjoint finite atom index sets `S_M` and `S_m`, the induced
membership substructure `(quasiSetUniverse S_M S_m).toSubstructure` satisfies all eight axioms and
first-order schemas of $Z\Phi$. -/
theorem isZPhiModel_quasiSetUniverse {S_M S_m : Finset ℕ} (hdisj : Disjoint S_M S_m) :
    IsZPhiModel (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) := by
  have hκ := isInaccessible_card_pureKernel
  have hQ_sub : quasiSetUniverse S_M S_m ⊆ zfaUniverse (S_M ∪ S_m) :=
    quasiSetUniverse_subset_zfaUniverse S_M S_m
  have hSets_sub_Q : zfaSets (S_M ∪ S_m) ⊆ quasiSetUniverse S_M S_m :=
    fun _ h ↦ ZFSet.mem_union.mpr (Or.inl h)
  have hsim_iff_inter : ∀ x y : (quasiSetUniverse S_M S_m).toSubstructure,
      Similar (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) x y ↔
        x.1 ∩ quasiSetUniverse S_M S_m = y.1 ∩ quasiSetUniverse S_M S_m := by
    intro x y; refine ⟨fun h ↦ ZFSet.ext fun u ↦ ?_, fun h t ↦ ?_⟩
    · simp only [ZFSet.mem_inter]
      exact ⟨fun ⟨hux, huQ⟩ ↦ ⟨(h ⟨u, huQ⟩).mp hux, huQ⟩,
        fun ⟨huy, huQ⟩ ↦ ⟨(h ⟨u, huQ⟩).mpr huy, huQ⟩⟩
    · exact ⟨fun htx ↦ (ZFSet.mem_inter.mp (h ▸ ZFSet.mem_inter.mpr ⟨htx, t.2⟩)).1,
        fun hty ↦ (ZFSet.mem_inter.mp (h.symm ▸ ZFSet.mem_inter.mpr ⟨hty, t.2⟩)).1⟩
  have hemp :
      SatisfiesZPhiAxiom (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) .zphi2EmptySet :=
    ⟨⟨∅, hSets_sub_Q (empty_mem_zfaSets _)⟩, fun y ↦ ZFSet.notMem_empty y.1⟩
  intro ax; cases ax with
  | zphi2EmptySet => exact hemp
  | zphi3Pair =>
      intro x y
      have hxVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub x.2
      have hyVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub y.2
      obtain ⟨hsx, hiffx⟩ := mem_quasiSimClass_iff_and_mem_zfaSets hdisj
        (fun _ h ↦ (ZFSet.mem_inter.mp h).2) (mem_zfaSets_iff.mp hxVis).2
      obtain ⟨hsy, hiffy⟩ := mem_quasiSimClass_iff_and_mem_zfaSets hdisj
        (fun _ h ↦ (ZFSet.mem_inter.mp h).2) (mem_zfaSets_iff.mp hyVis).2
      refine ⟨⟨_, hSets_sub_Q (union_mem_zfaSets hsx hsy)⟩, fun t ↦ ?_⟩
      rw [structMemRel_substructure, ZFSet.mem_union, hiffx, hiffy, hsim_iff_inter, hsim_iff_inter]
      exact or_congr (and_iff_right t.2) (and_iff_right t.2)
  | zphi4Power =>
      intro x; let xVis := x.1 ∩ quasiSetUniverse S_M S_m
      have hxVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub x.2
      have hpart : ∀ A ∈ xVis.powerset,
          quasiSimClass S_M S_m A ∈ zfaSets (S_M ∪ S_m) ∧
            ∀ z : ZFSet.{2}, z ∈ quasiSimClass S_M S_m A ↔
              z ∈ quasiSetUniverse S_M S_m ∧ z ∩ quasiSetUniverse S_M S_m = A := fun A hA ↦
        let hA_sub := ZFSet.mem_powerset.mp hA
        mem_quasiSimClass_iff_and_mem_zfaSets hdisj (fun _ h ↦ (ZFSet.mem_inter.mp (hA_sub h)).2)
          ((ZFSet.card_mono hA_sub).trans_lt (mem_zfaSets_iff.mp hxVis).2)
      let ySet : ZFSet.{2} := ⋃ s : Shrink.{2} xVis.powerset,
        quasiSimClass S_M S_m ((equivShrink.{2} xVis.powerset).symm s).1
      have hpow_card : xVis.powerset.card < pureKernel.card :=
        ZFSet.card_powerset xVis ▸ hκ.isStrongLimit.isStrongPrelimit (mem_zfaSets_iff.mp hxVis).2
      have hy_set : ySet ∈ zfaSets (S_M ∪ S_m) := iUnion_shrink_mem_zfaSets hpow_card _
        fun s ↦ (hpart _ ((equivShrink.{2} xVis.powerset).symm s).2).1
      refine ⟨⟨ySet, hSets_sub_Q hy_set⟩, fun t ↦ ?_⟩
      simp only [ySet, structMemRel_substructure, ZFSet.mem_iUnion]
      refine ⟨fun ⟨s, hts⟩ r hrt ↦ ?_, fun hr ↦ ?_⟩
      · let A := (equivShrink.{2} xVis.powerset).symm s
        have htA : t.1 ∩ quasiSetUniverse S_M S_m = A.1 := ((hpart A.1 A.2).2 t.1 |>.mp hts).2
        exact (ZFSet.mem_inter.mp
          (ZFSet.mem_powerset.mp A.2 (htA ▸ ZFSet.mem_inter.mpr ⟨hrt, r.2⟩))).1
      · have ht_pow : t.1 ∩ quasiSetUniverse S_M S_m ∈ xVis.powerset :=
          ZFSet.mem_powerset.mpr fun u hu ↦ let ⟨hut, huQ⟩ := ZFSet.mem_inter.mp hu
            ZFSet.mem_inter.mpr ⟨hr ⟨u, huQ⟩ hut, huQ⟩
        refine ⟨equivShrink.{2} xVis.powerset ⟨_, ht_pow⟩, ?_⟩
        rw [Equiv.symm_apply_apply]; exact ((hpart _ ht_pow).2 t.1).mpr ⟨t.2, rfl⟩
  | zphi5Union =>
      intro x; let xVis := x.1 ∩ quasiSetUniverse S_M S_m
      have hxVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub x.2
      let ySet : ZFSet.{2} :=
        ⋃ s : Shrink.{2} xVis, ((equivShrink.{2} xVis).symm s).1 ∩ quasiSetUniverse S_M S_m
      have hy_set : ySet ∈ zfaSets (S_M ∪ S_m) := iUnion_shrink_mem_zfaSets
        (mem_zfaSets_iff.mp hxVis).2 _ fun s ↦ inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub
          (ZFSet.mem_inter.mp ((equivShrink.{2} xVis).symm s).2).2
      refine ⟨⟨ySet, hSets_sub_Q hy_set⟩, fun z ↦ ?_⟩
      simp only [ySet, structMemRel_substructure, ZFSet.mem_iUnion, ZFSet.mem_inter]
      exact ⟨fun ⟨s, hzw, _⟩ ↦ let w := (equivShrink.{2} xVis).symm s
          ⟨⟨w.1, (ZFSet.mem_inter.mp w.2).2⟩, hzw, (ZFSet.mem_inter.mp w.2).1⟩,
        fun ⟨w, hzw, hwx⟩ ↦
          ⟨equivShrink.{2} xVis ⟨w.1, ZFSet.mem_inter.mpr ⟨hwx, w.2⟩⟩, by simpa using hzw, z.2⟩⟩
  | zphi6Separation =>
      intro k ψ p z; have hzVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub z.2
      let xSet := (z.1 ∩ quasiSetUniverse S_M S_m).sep fun y ↦ ∃ hy : y ∈ quasiSetUniverse S_M S_m,
        ψ.Realize (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) (Fin.cons ⟨y, hy⟩ p)
      refine ⟨⟨xSet, hSets_sub_Q (mem_zfaSets_of_subset ZFSet.sep_subset hzVis)⟩, fun y ↦ ?_⟩
      simp only [xSet, structMemRel_substructure, ZFSet.mem_sep, ZFSet.mem_inter]
      exact ⟨fun ⟨⟨hyz, _⟩, _, hψ⟩ ↦ ⟨hyz, hψ⟩, fun ⟨hyz, hψ⟩ ↦ ⟨⟨hyz, y.2⟩, y.2, hψ⟩⟩
  | zphi7Infinity =>
      let I : ZFSet.{2} := ZFSet.range fun n : ULift.{2} ℕ ↦ quasiNat S_M S_m n.down
      have hI_sub : I ⊆ zfaUniverse (S_M ∪ S_m) := fun z hz ↦ by
        obtain ⟨⟨n⟩, rfl⟩ := ZFSet.mem_range.mp hz
        exact hQ_sub (hSets_sub_Q (quasiNat_mem_zfaSets_and_subset hdisj n).1)
      have hI_card : I.card < pureKernel.card := by
        have hle : I.card ≤ Cardinal.mk (ULift.{2} ℕ) := by
          simpa [I] using ZFSet.lift_card_range_le.{2, 2}
            (f := fun n : ULift.{2} ℕ ↦ quasiNat S_M S_m n.down)
        simpa using hle.trans_lt hκ.aleph0_lt
      refine ⟨⟨I, hSets_sub_Q (mem_zfaSets_iff.mpr ⟨hI_sub, hI_card⟩)⟩,
        ⟨⟨∅, hSets_sub_Q (empty_mem_zfaSets _)⟩, fun t ↦ ZFSet.notMem_empty t.1,
          ZFSet.mem_range.mpr ⟨⟨0⟩, rfl⟩⟩, fun y hyI ↦ ?_⟩
      have hy_mem : y.1 ∈ I := hyI; obtain ⟨⟨n⟩, hy_eq⟩ := ZFSet.mem_range.mp hy_mem
      obtain ⟨hns, hnsub⟩ := quasiNat_mem_zfaSets_and_subset hdisj n
      obtain ⟨_, hsim_iff⟩ := mem_quasiSimClass_iff_and_mem_zfaSets hdisj hnsub
        (mem_zfaSets_iff.mp hns).2
      refine ⟨⟨quasiNat S_M S_m (n + 1),
        hSets_sub_Q (quasiNat_mem_zfaSets_and_subset hdisj (n + 1)).1⟩,
        ZFSet.mem_range.mpr ⟨⟨n + 1⟩, rfl⟩, fun t ↦ ?_⟩
      change t.1 ∈ quasiNat S_M S_m (n + 1) ↔
        t.1 ∈ y.1 ∨ Similar (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) t y
      rw [hsim_iff_inter, ← hy_eq, quasiNat, ZFSet.mem_union, hsim_iff]
      have hqn_inter : quasiNat S_M S_m n ∩ quasiSetUniverse S_M S_m = quasiNat S_M S_m n :=
        ZFSet.ext fun u ↦ ⟨fun h ↦ (ZFSet.mem_inter.mp h).1,
          fun h ↦ ZFSet.mem_inter.mpr ⟨h, hnsub h⟩⟩
      rw [hqn_inter]; exact or_congr_right (and_iff_right t.2)
  | zphi8Replacement =>
      intro k ψ p huniq z; let zVis := z.1 ∩ quasiSetUniverse S_M S_m
      have hzVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub z.2
      let fiber : Shrink.{2} zVis → ZFSet.{2} := fun r ↦
        let s := (equivShrink.{2} zVis).symm r
        let sQ : (quasiSetUniverse S_M S_m).toSubstructure := ⟨s.1, (ZFSet.mem_inter.mp s.2).2⟩
        let ys := Classical.choose (huniq sQ)
        (quasiSimClass S_M S_m (ys.1 ∩ quasiSetUniverse S_M S_m)).sep fun t ↦
          ∃ ht : t ∈ quasiSetUniverse S_M S_m,
            ψ.Realize (structMemRel (quasiSetUniverse S_M S_m).toSubstructure)
              (Fin.cons sQ (Fin.cons ⟨t, ht⟩ p))
      have hfib_set : ∀ r : Shrink.{2} zVis, fiber r ∈ zfaSets (S_M ∪ S_m) := fun r ↦ by
        let s := (equivShrink.{2} zVis).symm r
        let ys := Classical.choose (huniq ⟨s.1, (ZFSet.mem_inter.mp s.2).2⟩)
        have hysVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub ys.2
        obtain ⟨hsim_s, _⟩ := mem_quasiSimClass_iff_and_mem_zfaSets hdisj
          (fun _ h ↦ (ZFSet.mem_inter.mp h).2) (mem_zfaSets_iff.mp hysVis).2
        exact mem_zfaSets_of_subset ZFSet.sep_subset hsim_s
      let wSet : ZFSet.{2} := ⋃ r : Shrink.{2} zVis, fiber r
      refine ⟨⟨wSet, hSets_sub_Q
        (iUnion_shrink_mem_zfaSets (mem_zfaSets_iff.mp hzVis).2 fiber hfib_set)⟩, fun t ↦ ?_⟩
      simp only [wSet, structMemRel_substructure, ZFSet.mem_iUnion]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨s, hsz, hψ⟩ ↦ ?_⟩
      · obtain ⟨_, _, hψ⟩ := ZFSet.mem_sep.mp hr; let s := (equivShrink.{2} zVis).symm r
        exact ⟨⟨s.1, (ZFSet.mem_inter.mp s.2).2⟩, (ZFSet.mem_inter.mp s.2).1, hψ⟩
      · have hsVis : s.1 ∈ zVis := ZFSet.mem_inter.mpr ⟨hsz, s.2⟩
        refine ⟨equivShrink.{2} zVis ⟨s.1, hsVis⟩, ?_⟩
        dsimp only [fiber]; rw [Equiv.symm_apply_apply]
        have hs_eq :
            (⟨s.1, (ZFSet.mem_inter.mp hsVis).2⟩ : (quasiSetUniverse S_M S_m).toSubstructure) =
              s := rfl
        rw [hs_eq]; let ys := Classical.choose (huniq s)
        have hysVis := inter_mem_zfaSets_of_subset_zfaUniverse hQ_sub ys.2
        obtain ⟨_, hiff⟩ := mem_quasiSimClass_iff_and_mem_zfaSets hdisj
          (fun _ h ↦ (ZFSet.mem_inter.mp h).2) (mem_zfaSets_iff.mp hysVis).2
        have hsim_ty := similar_symm ((Classical.choose_spec (huniq s)).2 t hψ)
        exact ZFSet.mem_sep.mpr ⟨(hiff t.1).mpr ⟨t.2, (hsim_iff_inter t ys).mp hsim_ty⟩, t.2, hψ⟩
  | zphi9Regularity =>
      intro x hx; obtain ⟨t₀, ht₀⟩ := (exists_empty_and_not_similar_iff_exists_mem hemp x).mp hx
      let A : Set ZFSet.{2} := {y : ZFSet.{2} | y ∈ x.1 ∧ y ∈ quasiSetUniverse S_M S_m}
      have hA : A.Nonempty := ⟨t₀.1, ht₀, t₀.2⟩; have hm := ZFSet.mem_wf.min_mem A hA
      exact ⟨⟨ZFSet.mem_wf.min A hA, hm.2⟩, hm.1,
        fun t ⟨htx, htm⟩ ↦ ZFSet.mem_wf.not_lt_min A ⟨htx, t.2⟩ htm⟩

/-! #### Atom-dropped $Z\Phi$-model `(zfaSets S).toSubstructure` and LPII / substitutivity -/

/-- For every `S : Finset ℕ`, the atom-dropped cumulative hierarchy `(zfaSets S).toSubstructure` is
a model of $Z\Phi$. -/
theorem isZPhiModel_zfaSets (S : Finset ℕ) :
    IsZPhiModel (structMemRel (zfaSets S).toSubstructure) :=
  quasiSetUniverse_empty_left S ▸ isZPhiModel_quasiSetUniverse (Finset.disjoint_empty_left S)
/-- `pureKernel.toSubstructure` is a transitive model of $Z\Phi$. -/
theorem isZPhiModel_pureKernel : IsZPhiModel (structMemRel pureKernel.toSubstructure) :=
  zfaSets_empty ▸ isZPhiModel_zfaSets ∅
/-- In `(zfaSets S).toSubstructure`, `zfaAtoms S` has zero members because no atom belongs to
`zfaSets S`. -/
theorem zfaAtoms_empty_in_zfaSets (S : Finset ℕ) :
    ∀ t : (zfaSets S).toSubstructure,
      ¬ structMemRel (zfaSets S).toSubstructure t ⟨zfaAtoms S, zfaAtoms_mem_zfaSets S⟩ :=
  fun t ht ↦ notMem_zfaAtoms_of_mem_zfaSets t.2 ht
/-- Whenever `S` is nonempty, `zfaSets S` is not a transitive set. -/
theorem not_isTransitive_zfaSets {S : Finset ℕ} (hS : S.Nonempty) :
    ¬ (zfaSets S).IsTransitive := by
  obtain ⟨i, hi⟩ := hS; intro htr
  exact notMem_zfaAtoms_of_mem_zfaSets
    (htr.mem_trans (zfaAtom_mem_zfaAtoms_iff.mpr hi) (zfaAtoms_mem_zfaSets S))
    (zfaAtom_mem_zfaAtoms_iff.mpr hi)
/-- Every subset of `zfaAtoms S` belongs to `zfaSets S`. -/
theorem powerset_zfaAtoms_subset_zfaSets (S : Finset ℕ) : (zfaAtoms S).powerset ⊆ zfaSets S :=
  fun _ hB ↦ mem_zfaSets_of_subset (ZFSet.mem_powerset.mp hB) (zfaAtoms_mem_zfaSets S)
/-- `pureKernel ∪ (zfaAtoms S).powerset` is contained in `zfaSets S`. -/
theorem pureKernel_union_powerset_zfaAtoms_subset_zfaSets (S : Finset ℕ) :
    pureKernel ∪ (zfaAtoms S).powerset ⊆ zfaSets S :=
  fun _ hx ↦ (ZFSet.mem_union.mp hx).elim
    (fun hp ↦ pureKernel_subset_zfaSets S hp) (fun hb ↦ powerset_zfaAtoms_subset_zfaSets S hb)
/-- Every nonempty subset `B ⊆ zfaAtoms S` belongs to `zfaSets S`, lies outside `pureKernel`, and
appears empty inside `(zfaSets S).toSubstructure`. -/
theorem subset_zfaAtoms_empty_in_zfaSets_and_notMem_pureKernel {S : Finset ℕ} {B : ZFSet.{2}}
    (hB : B ⊆ zfaAtoms S) (hne : B.Nonempty) :
    ∃ hBs : B ∈ zfaSets S, B ∉ pureKernel ∧
      ∀ t : (zfaSets S).toSubstructure, ¬ structMemRel (zfaSets S).toSubstructure t ⟨B, hBs⟩ := by
  have hBs : B ∈ zfaSets S := powerset_zfaAtoms_subset_zfaSets S (ZFSet.mem_powerset.mpr hB)
  refine ⟨hBs, fun hpk ↦ ?_, fun t ht ↦ notMem_zfaAtoms_of_mem_zfaSets t.2 (hB ht)⟩
  obtain ⟨a, haB⟩ := hne
  exact notMem_zfaAtoms_of_mem_pureKernel (isTransitive_pureKernel.mem_trans haB hpk) (hB haB)
/-- `(zfaSets S).toSubstructure` contains `pureKernel.toSubstructure` as a transitive submodel
satisfying both $\mathrm{ZF}$ and $Z\Phi$. -/
theorem pureKernel_transitive_submodel_zfaSets (S : Finset ℕ) :
    pureKernel ⊆ zfaSets S ∧ pureKernel.IsTransitive ∧
      IsZFModelStructure pureKernel.toSubstructure ∧
      IsZPhiModel (structMemRel pureKernel.toSubstructure) :=
  ⟨pureKernel_subset_zfaSets S, isTransitive_pureKernel, isZFModelStructure_pureKernel,
    isZPhiModel_pureKernel⟩

/-- Violation of LPII and failure of substitutivity of `Similar` in `(zfaSets S).toSubstructure`:
for distinct `i, j ∈ S`, `{zfaAtom i}` and `{zfaAtom j}` belong to `zfaSets S` while `zfaAtom i`
and `zfaAtom j` do not, `{zfaAtom i}` and `{zfaAtom j}` are `Similar` yet unequal, and replacing
`{zfaAtom i}` by `{zfaAtom j}` in `v 0 ∈ v 1` at `{{zfaAtom i}} ∈ zfaSets S` flips truth. -/
theorem indiscernible_singletons_and_not_substitutive {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    zfaAtom i ∉ zfaSets S ∧ zfaAtom j ∉ zfaSets S ∧
      ∃ (u₁ u₂ w : (zfaSets S).toSubstructure),
        u₁.1 = {zfaAtom i} ∧ u₂.1 = {zfaAtom j} ∧ w.1 = {{zfaAtom i}} ∧
        Similar (structMemRel (zfaSets S).toSubstructure) u₁ u₂ ∧ u₁ ≠ u₂ ∧
        ZPhiFormula.Realize (structMemRel (zfaSets S).toSubstructure)
          (ZPhiBoundedFormula.mem (.inl 0) (.inl 1)) ![u₁, w] ∧
        ¬ ZPhiFormula.Realize (structMemRel (zfaSets S).toSubstructure)
          (ZPhiBoundedFormula.mem (.inl 0) (.inl 1)) ![u₂, w] := by
  have hai_not : zfaAtom i ∉ zfaSets S :=
    fun h ↦ notMem_zfaAtoms_of_mem_zfaSets h (zfaAtom_mem_zfaAtoms_iff.mpr hi)
  have haj_not : zfaAtom j ∉ zfaSets S :=
    fun h ↦ notMem_zfaAtoms_of_mem_zfaSets h (zfaAtom_mem_zfaAtoms_iff.mpr hj)
  have hu₁ : ({zfaAtom i} : ZFSet.{2}) ∈ zfaSets S := powerset_zfaAtoms_subset_zfaSets S
    (ZFSet.mem_powerset.mpr fun _ h ↦ ZFSet.mem_singleton.mp h ▸ zfaAtom_mem_zfaAtoms_iff.mpr hi)
  have hu₂ : ({zfaAtom j} : ZFSet.{2}) ∈ zfaSets S := powerset_zfaAtoms_subset_zfaSets S
    (ZFSet.mem_powerset.mpr fun _ h ↦ ZFSet.mem_singleton.mp h ▸ zfaAtom_mem_zfaAtoms_iff.mpr hj)
  have hw : ({{zfaAtom i}} : ZFSet.{2}) ∈ zfaSets S := mem_zfaSets_iff.mpr
    ⟨fun _ h ↦ ZFSet.mem_singleton.mp h ▸ mem_zfaUniverse_iff.mpr (Or.inl hu₁),
      ZFSet.card_singleton.symm ▸ isInaccessible_card_pureKernel.nat_lt 1⟩
  refine ⟨hai_not, haj_not, ⟨{zfaAtom i}, hu₁⟩, ⟨{zfaAtom j}, hu₂⟩, ⟨{{zfaAtom i}}, hw⟩,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact fun t ↦ ⟨fun ht ↦ (hai_not (ZFSet.mem_singleton.mp ht ▸ t.2)).elim,
      fun ht ↦ (haj_not (ZFSet.mem_singleton.mp ht ▸ t.2)).elim⟩
  · intro heq; have hval : ({zfaAtom i} : ZFSet.{2}) = {zfaAtom j} := congrArg Subtype.val heq
    exact hij (zfaAtom_injective (ZFSet.mem_singleton.mp (hval ▸ ZFSet.mem_singleton.mpr rfl)))
  · exact ZFSet.mem_singleton.mpr rfl
  · change ¬ (({zfaAtom j} : ZFSet.{2}) ∈ ({{zfaAtom i}} : ZFSet.{2}))
    rw [ZFSet.mem_singleton]; intro heq
    exact hij (zfaAtom_injective (ZFSet.mem_singleton.mp (heq.symm ▸ ZFSet.mem_singleton.mpr rfl)))
/-- Concrete specialization of `indiscernible_singletons_and_not_substitutive` at `S = {0, 1}`. -/
theorem indiscernible_singletons_and_not_substitutive_pair01 :
    let M := zfaSets ({0, 1} : Finset ℕ)
    IsZPhiModel (structMemRel M.toSubstructure) ∧ ¬ M.IsTransitive ∧
      ∃ (u₁ u₂ w : M.toSubstructure),
        Similar (structMemRel M.toSubstructure) u₁ u₂ ∧ u₁ ≠ u₂ ∧
        ZPhiFormula.Realize (structMemRel M.toSubstructure)
          (ZPhiBoundedFormula.mem (.inl 0) (.inl 1)) ![u₁, w] ∧
        ¬ ZPhiFormula.Realize (structMemRel M.toSubstructure)
          (ZPhiBoundedFormula.mem (.inl 0) (.inl 1)) ![u₂, w] := by
  obtain ⟨_, _, u₁, u₂, w, _, _, _, hsim, hne, hmem, hnmem⟩ :=
    indiscernible_singletons_and_not_substitutive (S := {0, 1}) (i := 0) (j := 1)
      (by decide) (by decide) (by decide)
  exact ⟨isZPhiModel_zfaSets {0, 1}, not_isTransitive_zfaSets ⟨0, by decide⟩,
    u₁, u₂, w, hsim, hne, hmem, hnmem⟩
/-- In the genuine set-membership $Z\Phi$-model `(zfaSets S).toSubstructure` over any nonempty
finite atom set `S`, every `n : ℕ` admits distinct `n`-th $Z\Phi$-finite ordinals. -/
theorem exists_distinct_isZPhiFiniteOrdinal_zfaSets {S : Finset ℕ} (hS : S.Nonempty) (n : ℕ) :
    ∃ x y : (zfaSets S).toSubstructure, x ≠ y ∧
      IsZPhiFiniteOrdinal (structMemRel (zfaSets S).toSubstructure) n x ∧
      IsZPhiFiniteOrdinal (structMemRel (zfaSets S).toSubstructure) n y := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨w, hw⟩ := exists_isZPhiFiniteOrdinal_of_isZPhiModel (isZPhiModel_zfaSets S) n
  let x₁ : (zfaSets S).toSubstructure :=
    ⟨w.1 \ zfaAtoms S, mem_zfaSets_of_subset (fun _ h ↦ (ZFSet.mem_sdiff.mp h).1) w.2⟩
  let x₂ : (zfaSets S).toSubstructure :=
    ⟨w.1 ∪ zfaAtoms S, union_mem_zfaSets w.2 (zfaAtoms_mem_zfaSets S)⟩
  have hsim₁ : Similar (structMemRel (zfaSets S).toSubstructure) w x₁ := fun t ↦ by
    simp [x₁, notMem_zfaAtoms_of_mem_zfaSets t.2]
  have hsim₂ : Similar (structMemRel (zfaSets S).toSubstructure) w x₂ := fun t ↦ by
    simp [x₂, notMem_zfaAtoms_of_mem_zfaSets t.2]
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have hval := congrArg (zfaAtom i ∈ ·.1) h; simp [x₁, x₂, hi] at hval
  exact ⟨x₁, x₂, hne, (isZPhiFiniteOrdinal_iff_of_similar hsim₁).mp hw,
    (isZPhiFiniteOrdinal_iff_of_similar hsim₂).mp hw⟩
/-- Concrete specialization of `exists_distinct_isZPhiFiniteOrdinal_zfaSets` at `S = {0, 1}`. -/
theorem exists_distinct_isZPhiFiniteOrdinal_zfaSets_pair01 (n : ℕ) :
    ∃ x y : (zfaSets ({0, 1} : Finset ℕ)).toSubstructure, x ≠ y ∧
      IsZPhiFiniteOrdinal (structMemRel (zfaSets ({0, 1} : Finset ℕ)).toSubstructure) n x ∧
      IsZPhiFiniteOrdinal (structMemRel (zfaSets ({0, 1} : Finset ℕ)).toSubstructure) n y :=
  exists_distinct_isZPhiFiniteOrdinal_zfaSets ⟨0, by decide⟩ n

/-! #### Quasi-set macro-atoms vs. micro-atoms in `(quasiSetUniverse S_M S_m).toSubstructure` -/

/-- `pureKernel` is contained in `quasiSetUniverse S_M S_m` for all `S_M S_m : Finset ℕ`. -/
theorem pureKernel_subset_quasiSetUniverse (S_M S_m : Finset ℕ) :
    pureKernel ⊆ quasiSetUniverse S_M S_m :=
  fun _ hx ↦ ZFSet.mem_union.mpr (Or.inl (pureKernel_subset_zfaSets (S_M ∪ S_m) hx))
/-- Whenever `S_M ∪ S_m` is nonempty, `quasiSetUniverse S_M S_m` is non-transitive. -/
theorem not_isTransitive_quasiSetUniverse {S_M S_m : Finset ℕ} (h : (S_M ∪ S_m).Nonempty) :
    ¬ (quasiSetUniverse S_M S_m).IsTransitive := by
  obtain ⟨i, hi⟩ := h; intro htr
  by_cases hiM : i ∈ S_M
  · have haQ : zfaAtom i ∈ quasiSetUniverse S_M S_m :=
      ZFSet.mem_union.mpr (Or.inr (zfaAtom_mem_zfaAtoms_iff.mpr hiM))
    exact zfaAtomSeed_notMem_zfaUniverse (S_M ∪ S_m) i
      (quasiSetUniverse_subset_zfaUniverse S_M S_m
        (htr.mem_trans (ZFSet.mem_singleton.mpr rfl) haQ))
  · have hsing : ({zfaAtom i} : ZFSet.{2}) ∈ quasiSetUniverse S_M S_m :=
      ZFSet.mem_union.mpr (Or.inl (powerset_zfaAtoms_subset_zfaSets (S_M ∪ S_m)
        (ZFSet.mem_powerset.mpr fun _ hm ↦ ZFSet.mem_singleton.mp hm ▸
          zfaAtom_mem_zfaAtoms_iff.mpr hi)))
    rcases ZFSet.mem_union.mp (htr.mem_trans (ZFSet.mem_singleton.mpr rfl) hsing) with has | haM
    · exact notMem_zfaAtoms_of_mem_zfaSets has (zfaAtom_mem_zfaAtoms_iff.mpr hi)
    · exact hiM (zfaAtom_mem_zfaAtoms_iff.mp haM)
/-- Macro-atom singletons vs. micro-atom singletons in `(quasiSetUniverse S_M S_m).toSubstructure`:
for disjoint nonempty `S_M` and `S_m`, `quasiSetUniverse S_M S_m` is a non-transitive $Z\Phi$-model
containing `pureKernel`, distinguishing distinct macro-atom singletons (`¬ Similar`) while
rendering distinct micro-atom singletons indiscernible (`Similar` yet unequal). -/
theorem quasiSetUniverse_macro_micro_dichotomy {S_M S_m : Finset ℕ}
    (hdisj : Disjoint S_M S_m) {i j k l : ℕ}
    (hi : i ∈ S_M) (hj : j ∈ S_M) (hij : i ≠ j)
    (hk : k ∈ S_m) (hl : l ∈ S_m) (hkl : k ≠ l) :
    IsZPhiModel (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) ∧
      ¬ (quasiSetUniverse S_M S_m).IsTransitive ∧ pureKernel ⊆ quasiSetUniverse S_M S_m ∧
      (∃ m₁ m₂ : (quasiSetUniverse S_M S_m).toSubstructure, m₁.1 = {zfaAtom i} ∧
        m₂.1 = {zfaAtom j} ∧
        ¬ Similar (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) m₁ m₂) ∧
      (∃ μ₁ μ₂ : (quasiSetUniverse S_M S_m).toSubstructure, μ₁.1 = {zfaAtom k} ∧
        μ₂.1 = {zfaAtom l} ∧
        Similar (structMemRel (quasiSetUniverse S_M S_m).toSubstructure) μ₁ μ₂ ∧ μ₁ ≠ μ₂) := by
  have mkSing : ∀ r ∈ S_M ∪ S_m, ({zfaAtom r} : ZFSet.{2}) ∈ quasiSetUniverse S_M S_m :=
    fun r hr ↦ ZFSet.mem_union.mpr (Or.inl (powerset_zfaAtoms_subset_zfaSets (S_M ∪ S_m)
      (ZFSet.mem_powerset.mpr fun _ h ↦ ZFSet.mem_singleton.mp h ▸
        zfaAtom_mem_zfaAtoms_iff.mpr hr)))
  have haM : zfaAtom i ∈ quasiSetUniverse S_M S_m :=
    ZFSet.mem_union.mpr (Or.inr (zfaAtom_mem_zfaAtoms_iff.mpr hi))
  refine ⟨isZPhiModel_quasiSetUniverse hdisj,
    not_isTransitive_quasiSetUniverse ⟨i, Finset.mem_union.mpr (Or.inl hi)⟩,
    pureKernel_subset_quasiSetUniverse S_M S_m,
    ⟨⟨{zfaAtom i}, mkSing i (Finset.mem_union.mpr (Or.inl hi))⟩,
     ⟨{zfaAtom j}, mkSing j (Finset.mem_union.mpr (Or.inl hj))⟩, rfl, rfl, fun hsim ↦ ?_⟩,
    ⟨⟨{zfaAtom k}, mkSing k (Finset.mem_union.mpr (Or.inr hk))⟩,
     ⟨{zfaAtom l}, mkSing l (Finset.mem_union.mpr (Or.inr hl))⟩, rfl, rfl,
      fun t ↦ ?_, fun heq ↦ ?_⟩⟩
  · exact hij (zfaAtom_injective
      (ZFSet.mem_singleton.mp ((hsim ⟨zfaAtom i, haM⟩).mp (ZFSet.mem_singleton.mpr rfl))))
  · have htk : t.1 ≠ zfaAtom k := fun h ↦
      notMem_micro_of_mem_quasiSetUniverse hdisj t.2 (h ▸ zfaAtom_mem_zfaAtoms_iff.mpr hk)
    have htl : t.1 ≠ zfaAtom l := fun h ↦
      notMem_micro_of_mem_quasiSetUniverse hdisj t.2 (h ▸ zfaAtom_mem_zfaAtoms_iff.mpr hl)
    exact ⟨fun hm ↦ (htk (ZFSet.mem_singleton.mp hm)).elim,
      fun hm ↦ (htl (ZFSet.mem_singleton.mp hm)).elim⟩
  · have hval : ({zfaAtom k} : ZFSet.{2}) = {zfaAtom l} := congrArg Subtype.val heq
    exact hkl (zfaAtom_injective (ZFSet.mem_singleton.mp (hval ▸ ZFSet.mem_singleton.mpr rfl)))
/-- Unconditional specialization of `quasiSetUniverse_macro_micro_dichotomy` at `S_M = {0, 1}` and
`S_m = {2, 3}`. -/
theorem quasiSetUniverse_macro_micro_dichotomy_pair01_23 :
    let Q := quasiSetUniverse ({0, 1} : Finset ℕ) ({2, 3} : Finset ℕ)
    IsZPhiModel (structMemRel Q.toSubstructure) ∧ ¬ Q.IsTransitive ∧ pureKernel ⊆ Q ∧
      (∃ m₁ m₂ : Q.toSubstructure, m₁.1 = {zfaAtom 0} ∧ m₂.1 = {zfaAtom 1} ∧
        ¬ Similar (structMemRel Q.toSubstructure) m₁ m₂) ∧
      (∃ μ₁ μ₂ : Q.toSubstructure, μ₁.1 = {zfaAtom 2} ∧ μ₂.1 = {zfaAtom 3} ∧
        Similar (structMemRel Q.toSubstructure) μ₁ μ₂ ∧ μ₁ ≠ μ₂) :=
  quasiSetUniverse_macro_micro_dichotomy (by decide) (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 5. Disproofs of literal unclosed sub-universes `s ∪ a` and `s ∪ ℘(a)` -/

/-- For any nonempty `S : Finset ℕ`, the literal unclosed union `(pureKernel ∪ zfaAtoms S)` fails
$\mathrm{ZFA}$ Pairing (`zfaPair`) because no element contains `zfaAtom i`. -/
theorem not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms {S : Finset ℕ} (hS : S.Nonempty) :
    ¬ SatisfiesZFAAxiom (structMemRel (pureKernel ∪ zfaAtoms S).toSubstructure)
        (fun u ↦ u.1 ∈ pureKernel) .zfaPair := by
  obtain ⟨i, hi⟩ := hS; intro hpair
  let a : (pureKernel ∪ zfaAtoms S).toSubstructure :=
    ⟨zfaAtom i, ZFSet.mem_union.mpr (Or.inr (zfaAtom_mem_zfaAtoms_iff.mpr hi))⟩
  obtain ⟨z, hz_pk, hz⟩ := hpair a a
  exact notMem_zfaAtoms_of_mem_pureKernel
    (isTransitive_pureKernel.mem_trans ((hz a).mpr (Or.inl rfl)) hz_pk)
    (zfaAtom_mem_zfaAtoms_iff.mpr hi)
/-- Unconditional specialization of `not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms` at
`S = {0, 1}`. -/
theorem not_isZFAModel_pureKernel_union_zfaAtoms_pair01 :
    ¬ IsZFAModel (structMemRel (pureKernel ∪ zfaAtoms ({0, 1} : Finset ℕ)).toSubstructure)
        (fun u ↦ u.1 ∈ pureKernel) :=
  fun h ↦ not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms ⟨0, by decide⟩ (h .zfaPair)

/-- Structural obstruction in `s ∪ a.powerset`: for any transitive set `s : ZFSet.{u}` and any set
`a : ZFSet.{u}` not contained in `s` (`a₀ ∈ a` with `a₀ ∉ s`), no element `z ∈ s ∪ a.powerset`
contains `a` (`a ∉ z`). -/
theorem notMem_of_mem_union_powerset {s a a₀ z : ZFSet.{u}}
    (hs : s.IsTransitive) (ha₀ : a₀ ∈ a) (ha₀s : a₀ ∉ s) (hz : z ∈ s ∪ a.powerset) : a ∉ z := by
  intro haz; rcases ZFSet.mem_union.mp hz with hzs | hzp
  · exact ha₀s (hs.mem_trans ha₀ (hs.mem_trans haz hzs))
  · exact ZFSet.mem_irrefl a (ZFSet.mem_powerset.mp hzp haz)
/-- General disproof of literal `s ∪ ℘(a)`: for any transitive set `s : ZFSet.{u}` and set
`a : ZFSet.{u}` having `a₀ ∈ a` with `a₀ ∉ s`, `(s ∪ a.powerset).toSubstructure` refutes both
`zphi3Pair` and `zphi4Power`, hence is never a model of $Z\Phi$. -/
theorem not_satisfiesZPhiAxiom_pair_and_power_union_powerset {s a a₀ : ZFSet.{u}}
    (hs : s.IsTransitive) (ha₀ : a₀ ∈ a) (ha₀s : a₀ ∉ s) :
    ¬ SatisfiesZPhiAxiom (structMemRel (s ∪ a.powerset).toSubstructure) .zphi3Pair ∧
      ¬ SatisfiesZPhiAxiom (structMemRel (s ∪ a.powerset).toSubstructure) .zphi4Power ∧
      ¬ IsZPhiModel (structMemRel (s ∪ a.powerset).toSubstructure) := by
  let aSub : (s ∪ a.powerset).toSubstructure :=
    ⟨a, ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_powerset.mpr fun _ h ↦ h))⟩
  have hnPair : ¬ SatisfiesZPhiAxiom (structMemRel (s ∪ a.powerset).toSubstructure) .zphi3Pair :=
    fun hpair ↦ let ⟨z, hz⟩ := hpair aSub aSub
      notMem_of_mem_union_powerset hs ha₀ ha₀s z.2 ((hz aSub).mpr (Or.inl (similar_refl aSub)))
  have hnPow : ¬ SatisfiesZPhiAxiom (structMemRel (s ∪ a.powerset).toSubstructure) .zphi4Power :=
    fun hpow ↦ let ⟨y, hy⟩ := hpow aSub
      notMem_of_mem_union_powerset hs ha₀ ha₀s y.2 ((hy aSub).mpr fun _ h ↦ h)
  exact ⟨hnPair, hnPow, fun hM ↦ hnPair (hM .zphi3Pair)⟩
/-- Complete disproof of the literal unclosed union `pureKernel ∪ (zfaAtoms S).powerset`: for any
nonempty `S : Finset ℕ`, `(pureKernel ∪ (zfaAtoms S).powerset).toSubstructure` fails `zphi3Pair`,
`zphi4Power`, `zphi7Infinity`, and `zphi8Replacement`, hence is not a model of $Z\Phi$. -/
theorem not_isZPhiModel_pureKernel_union_powerset_zfaAtoms {S : Finset ℕ} (hS : S.Nonempty) :
    let M := pureKernel ∪ (zfaAtoms S).powerset
    ¬ SatisfiesZPhiAxiom (structMemRel M.toSubstructure) .zphi3Pair ∧
      ¬ SatisfiesZPhiAxiom (structMemRel M.toSubstructure) .zphi4Power ∧
      ¬ SatisfiesZPhiAxiom (structMemRel M.toSubstructure) .zphi7Infinity ∧
      ¬ SatisfiesZPhiAxiom (structMemRel M.toSubstructure) .zphi8Replacement ∧
      ¬ IsZPhiModel (structMemRel M.toSubstructure) := by
  obtain ⟨i, hi⟩ := hS; let a := zfaAtoms S; let M := pureKernel ∪ a.powerset
  have ha₀ : zfaAtom i ∈ a := zfaAtom_mem_zfaAtoms_iff.mpr hi
  have ha₀s : zfaAtom i ∉ pureKernel := fun h ↦ notMem_zfaAtoms_of_mem_pureKernel h ha₀
  obtain ⟨hn3, hn4, hnM⟩ :=
    not_satisfiesZPhiAxiom_pair_and_power_union_powerset isTransitive_pureKernel ha₀ ha₀s
  let aSub : M.toSubstructure :=
    ⟨a, ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_powerset.mpr fun _ h ↦ h))⟩
  have hn7 : ¬ SatisfiesZPhiAxiom (structMemRel M.toSubstructure) .zphi7Infinity := by
    rintro ⟨I, ⟨e, he_emp, heI⟩, hstep⟩; obtain ⟨s₁, _, hs₁⟩ := hstep e heI
    have ha_emp : ∀ t : M.toSubstructure, ¬ structMemRel M.toSubstructure t aSub := fun t ht ↦
      (ZFSet.mem_union.mp t.2).elim (fun htp ↦ notMem_zfaAtoms_of_mem_pureKernel htp ht)
        (fun hta ↦ notMem_zfaAtoms_of_subset_zfaUniverse
          (fun _ h ↦ ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_powerset.mp hta h))) ht)
    have hsim : Similar (structMemRel M.toSubstructure) aSub e :=
      fun t ↦ ⟨fun h ↦ (ha_emp t h).elim, fun h ↦ (he_emp t h).elim⟩
    exact notMem_of_mem_union_powerset isTransitive_pureKernel ha₀ ha₀s s₁.2
      ((hs₁ aSub).mpr (Or.inr hsim))
  have hn8 : ¬ SatisfiesZPhiAxiom (structMemRel M.toSubstructure) .zphi8Replacement := by
    intro hrep; let ψ : ZPhiFormula (Fin (1 + 2)) := zphiSimilar (.inl 1) (.inl 2)
    let p : Fin 1 → M.toSubstructure := ![aSub]
    have huniq : ∀ x : M.toSubstructure, ∃ y : M.toSubstructure,
        ψ.Realize (structMemRel M.toSubstructure) (Fin.cons x (Fin.cons y p)) ∧
        ∀ y' : M.toSubstructure,
          ψ.Realize (structMemRel M.toSubstructure) (Fin.cons x (Fin.cons y' p)) →
          Similar (structMemRel M.toSubstructure) y y' := fun _ ↦
      ⟨aSub, by simp [ψ, ZPhiFormula.realize_def, p], fun y' hy' ↦ by
        have h : Similar (structMemRel M.toSubstructure) y' aSub := by
          simpa [ψ, ZPhiFormula.realize_def, p] using hy'
        exact similar_symm h⟩
    have he_pk : (∅ : ZFSet.{2}) ∈ M := ZFSet.mem_union.mpr (Or.inl empty_mem_pureKernel)
    have hse_pk : ({∅} : ZFSet.{2}) ∈ M := ZFSet.mem_union.mpr
      (Or.inl (ZFSet.IsGrothendieckUniverse.singleton_mem empty_mem_pureKernel))
    obtain ⟨w, hw⟩ := hrep 1 ψ p huniq ⟨{∅}, hse_pk⟩
    exact notMem_of_mem_union_powerset isTransitive_pureKernel ha₀ ha₀s w.2
      ((hw aSub).mpr ⟨⟨∅, he_pk⟩, ZFSet.mem_singleton.mpr rfl,
        by simp [ψ, ZPhiFormula.realize_def, p]⟩)
  exact ⟨hn3, hn4, hn7, hn8, hnM⟩
/-- Unconditional specialization of `not_isZPhiModel_pureKernel_union_powerset_zfaAtoms` at
`S = {0, 1}`. -/
theorem not_isZPhiModel_pureKernel_union_powerset_zfaAtoms_pair01 :
    ¬ IsZPhiModel
      (structMemRel (pureKernel ∪ (zfaAtoms ({0, 1} : Finset ℕ)).powerset).toSubstructure) :=
  (not_isZPhiModel_pureKernel_union_powerset_zfaAtoms ⟨0, by decide⟩).2.2.2.2

end Papers.arxiv_2410_19976

end
