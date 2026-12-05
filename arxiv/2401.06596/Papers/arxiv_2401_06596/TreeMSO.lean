module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.ParityTreeEmptiness
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Monadic Second-Order Logic over the Infinite `Γ`-Tree and Rabin's Tree Theorem

Formalizes Section 4's MSO logic over the infinite `Γ`-tree `(Γ*, (S_γ)_{γ ∈ Γ})`
(`main.tex:638-653`) and proves **Theorem 8 (`\label{thm:Rabin}`, Rabin 1969)** unconditionally
under standard Lean axioms by translating MSO formulas to nondeterministic parity tree automata
(`msoToNPTA`) and applying the computable emptiness solver and Moore-tree model extractor from
`ParityTreeEmptiness.lean`.

## Main definitions

- `MSOFormula`: syntax of MSO formulas with `m` free first-order and `k` free second-order
  variables over the infinite `Γ`-tree.
- `MSOFormula.Realize`: standard Tarski semantics over `(List Γ, S_γ)`.
- `MSOFormula.mapVars`: simultaneous variable renaming/weakening.
- `MSOFormula.prefixFormulaList`: the prefix MSO formula from `main.tex:644`.
- `msoToNPTA`: computable translation from `MSOFormula Γ m k` to an `NPTA`.
- `decideMSOSat`: computable decision procedure for MSO satisfiability (`Theorem 8`, part 1).
- `constructRegularModel`: computable construction of regular languages (Mathlib `DFA`s) realizing
  any satisfiable MSO formula (`Theorem 8`, part 2).

## Main results

- `MSOFormula.prefixFormulaList_realize`: correctness of the prefix formula from `main.tex:644`.
- `msoToNPTA_accepts_iff`: semantic equivalence between `MSOFormula.Realize` and `NPTA.Accepts`.
- `decideMSOSat_eq_true_iff`, `instDecidableMSOSat`: decidability of MSO satisfiability over the
  infinite `Γ`-tree (**Theorem 8**, part 1).
- `exists_regular_model_of_satisfiable`, `constructRegularModel_spec`: regular model property and
  effective regular model construction (**Theorem 8**, part 2).
-/

namespace Papers.arxiv_2401_06596

public section

/-! ### Syntax and semantics of MSO over the infinite `Γ`-tree -/

/-- Monadic second-order (MSO) formulas over the infinite `Γ`-tree `(Γ*, (S_γ)_{γ ∈ Γ})` with
`m` free first-order variables (`Fin m`) and `k` free second-order (set) variables (`Fin k`). -/
inductive MSOFormula (Γ : Type*) : ℕ → ℕ → Type _
  /-- First-order equality `x_i = x_j`. -/
  | eq {m k : ℕ} (i j : Fin m) : MSOFormula Γ m k
  /-- Successor relation `S_γ(x_i, x_j)`, meaning `x_j = x_i ++ [γ]`. -/
  | succ {m k : ℕ} (γ : Γ) (i j : Fin m) : MSOFormula Γ m k
  /-- Set membership `x_i ∈ X_j`. -/
  | mem {m k : ℕ} (i : Fin m) (X : Fin k) : MSOFormula Γ m k
  /-- Logical falsum `⊥`. -/
  | falsum {m k : ℕ} : MSOFormula Γ m k
  /-- Logical implication `φ → ψ`. -/
  | imp {m k : ℕ} (φ ψ : MSOFormula Γ m k) : MSOFormula Γ m k
  /-- Existential first-order quantification `∃ x, φ`. -/
  | exFO {m k : ℕ} (φ : MSOFormula Γ (m + 1) k) : MSOFormula Γ m k
  /-- Existential second-order quantification `∃ X, φ`. -/
  | exSO {m k : ℕ} (φ : MSOFormula Γ m (k + 1)) : MSOFormula Γ m k

/-- Standard Tarski semantics of `MSOFormula Γ m k` over the infinite `Γ`-tree `(List Γ, S_γ)`. -/
def MSOFormula.Realize {Γ : Type*} :
    ∀ {m k : ℕ}, MSOFormula Γ m k → (Fin m → List Γ) → (Fin k → Set (List Γ)) → Prop
  | _, _, .eq i j, xs, _ => xs i = xs j
  | _, _, .succ γ i j, xs, _ => xs j = xs i ++ [γ]
  | _, _, .mem i X, xs, Xs => xs i ∈ Xs X
  | _, _, .falsum, _, _ => False
  | _, _, .imp φ ψ, xs, Xs => φ.Realize xs Xs → ψ.Realize xs Xs
  | _, _, .exFO φ, xs, Xs => ∃ x : List Γ, φ.Realize (Fin.cons x xs) Xs
  | _, _, .exSO φ, xs, Xs => ∃ X : Set (List Γ), φ.Realize xs (Fin.cons X Xs)

@[simp]
theorem MSOFormula.realize_eq {Γ : Type*} {m k : ℕ} (i j : Fin m)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.eq (Γ := Γ) i j).Realize xs Xs ↔ xs i = xs j := Iff.rfl

@[simp]
theorem MSOFormula.realize_succ {Γ : Type*} {m k : ℕ} (γ : Γ) (i j : Fin m)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.succ γ i j).Realize xs Xs ↔ xs j = xs i ++ [γ] := Iff.rfl

@[simp]
theorem MSOFormula.realize_mem {Γ : Type*} {m k : ℕ} (i : Fin m) (X : Fin k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.mem (Γ := Γ) i X).Realize xs Xs ↔ xs i ∈ Xs X := Iff.rfl

@[simp]
theorem MSOFormula.realize_falsum {Γ : Type*} {m k : ℕ}
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.falsum (Γ := Γ) (m := m) (k := k)).Realize xs Xs ↔ False := Iff.rfl

@[simp]
theorem MSOFormula.realize_imp {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (φ.imp ψ).Realize xs Xs ↔ (φ.Realize xs Xs → ψ.Realize xs Xs) := Iff.rfl

@[simp]
theorem MSOFormula.realize_exFO {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ (m + 1) k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    φ.exFO.Realize xs Xs ↔ ∃ x : List Γ, φ.Realize (Fin.cons x xs) Xs := Iff.rfl

@[simp]
theorem MSOFormula.realize_exSO {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ m (k + 1))
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    φ.exSO.Realize xs Xs ↔ ∃ X : Set (List Γ), φ.Realize xs (Fin.cons X Xs) := Iff.rfl

/-! ### Variable renaming and derived connectives -/

/-- Simultaneous renaming/weakening of free first-order and second-order variables. -/
def MSOFormula.mapVars {Γ : Type*} :
    ∀ {m₁ k₁ m₂ k₂ : ℕ}, (Fin m₁ → Fin m₂) → (Fin k₁ → Fin k₂) →
      MSOFormula Γ m₁ k₁ → MSOFormula Γ m₂ k₂
  | _, _, _, _, fFO, _, .eq i j => .eq (fFO i) (fFO j)
  | _, _, _, _, fFO, _, .succ γ i j => .succ γ (fFO i) (fFO j)
  | _, _, _, _, fFO, fSO, .mem i X => .mem (fFO i) (fSO X)
  | _, _, _, _, _, _, .falsum => .falsum
  | _, _, _, _, fFO, fSO, .imp φ ψ => .imp (φ.mapVars fFO fSO) (ψ.mapVars fFO fSO)
  | _, _, _, _, fFO, fSO, .exFO φ =>
      .exFO (φ.mapVars (Fin.cases 0 (fun i => (fFO i).succ)) fSO)
  | _, _, _, _, fFO, fSO, .exSO φ =>
      .exSO (φ.mapVars fFO (Fin.cases 0 (fun j => (fSO j).succ)))

/-- Semantic invariance of `MSOFormula.mapVars`. -/
theorem MSOFormula.mapVars_realize {Γ : Type*} :
    ∀ {m₁ k₁ m₂ k₂ : ℕ} (fFO : Fin m₁ → Fin m₂) (fSO : Fin k₁ → Fin k₂)
      (φ : MSOFormula Γ m₁ k₁) (xs : Fin m₂ → List Γ) (Xs : Fin k₂ → Set (List Γ)),
      (φ.mapVars fFO fSO).Realize xs Xs ↔ φ.Realize (xs ∘ fFO) (Xs ∘ fSO)
  | _, _, _, _, _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, .succ _ _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, _, _, fFO, fSO, .imp φ ψ, xs, Xs => by
      simp only [mapVars, realize_imp, mapVars_realize fFO fSO φ, mapVars_realize fFO fSO ψ]
  | _, _, _, _, fFO, fSO, .exFO φ, xs, Xs => by
      simp only [mapVars, realize_exFO]
      refine exists_congr fun x => ?_
      rw [mapVars_realize]
      have hcomp : Fin.cons x xs ∘ Fin.cases 0 (fun i => (fFO i).succ) = Fin.cons x (xs ∘ fFO) := by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp
      rw [hcomp]
  | _, _, _, _, fFO, fSO, .exSO φ, xs, Xs => by
      simp only [mapVars, realize_exSO]
      refine exists_congr fun X => ?_
      rw [mapVars_realize]
      have hcomp : Fin.cons X Xs ∘ Fin.cases 0 (fun j => (fSO j).succ) = Fin.cons X (Xs ∘ fSO) := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp
      rw [hcomp]

/-- Negation `¬ φ`. -/
def MSOFormula.not {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ m k) : MSOFormula Γ m k :=
  φ.imp .falsum

/-- Truth constant `⊤`. -/
def MSOFormula.top {Γ : Type*} {m k : ℕ} : MSOFormula Γ m k :=
  MSOFormula.falsum.not

/-- Disjunction `φ ∨ ψ`. -/
def MSOFormula.or {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k) : MSOFormula Γ m k :=
  φ.not.imp ψ

/-- Conjunction `φ ∧ ψ`. -/
def MSOFormula.and {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k) : MSOFormula Γ m k :=
  (φ.imp ψ.not).not

/-- Bi-implication `φ ↔ ψ`. -/
def MSOFormula.iff {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k) : MSOFormula Γ m k :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Universal first-order quantification `∀ x, φ`. -/
def MSOFormula.allFO {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ (m + 1) k) : MSOFormula Γ m k :=
  φ.not.exFO.not

/-- Universal second-order quantification `∀ X, φ`. -/
def MSOFormula.allSO {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ m (k + 1)) : MSOFormula Γ m k :=
  φ.not.exSO.not

/-- Finite disjunction over a list of MSO formulas. -/
def MSOFormula.bigOr {Γ : Type*} {m k : ℕ} (l : List (MSOFormula Γ m k)) : MSOFormula Γ m k :=
  l.foldr MSOFormula.or .falsum

/-- Finite conjunction over a list of MSO formulas. -/
def MSOFormula.bigAnd {Γ : Type*} {m k : ℕ} (l : List (MSOFormula Γ m k)) : MSOFormula Γ m k :=
  l.foldr MSOFormula.and .top

/-- Finite disjunction indexed by `Fin n`. -/
def MSOFormula.finOr {Γ : Type*} {m k n : ℕ} (f : Fin n → MSOFormula Γ m k) : MSOFormula Γ m k :=
  MSOFormula.bigOr ((List.finRange n).map f)

/-- Finite conjunction indexed by `Fin n`. -/
def MSOFormula.finAnd {Γ : Type*} {m k n : ℕ} (f : Fin n → MSOFormula Γ m k) : MSOFormula Γ m k :=
  MSOFormula.bigAnd ((List.finRange n).map f)

@[simp]
theorem MSOFormula.realize_not {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    φ.not.Realize xs Xs ↔ ¬ φ.Realize xs Xs := Iff.rfl

@[simp]
theorem MSOFormula.realize_top {Γ : Type*} {m k : ℕ}
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.top (Γ := Γ) (m := m) (k := k)).Realize xs Xs ↔ True := by
  simp [top, not]

@[simp]
theorem MSOFormula.realize_or {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (φ.or ψ).Realize xs Xs ↔ (φ.Realize xs Xs ∨ ψ.Realize xs Xs) := by
  simp only [or, realize_imp, realize_not]
  tauto

@[simp]
theorem MSOFormula.realize_and {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (φ.and ψ).Realize xs Xs ↔ (φ.Realize xs Xs ∧ ψ.Realize xs Xs) := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp]
theorem MSOFormula.realize_iff {Γ : Type*} {m k : ℕ} (φ ψ : MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (φ.iff ψ).Realize xs Xs ↔ (φ.Realize xs Xs ↔ ψ.Realize xs Xs) := by
  simp only [MSOFormula.iff, realize_and, realize_imp, iff_iff_implies_and_implies]

@[simp]
theorem MSOFormula.realize_allFO {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ (m + 1) k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    φ.allFO.Realize xs Xs ↔ ∀ x : List Γ, φ.Realize (Fin.cons x xs) Xs := by
  simp only [allFO, realize_not, realize_exFO, not_exists, not_not]

@[simp]
theorem MSOFormula.realize_allSO {Γ : Type*} {m k : ℕ} (φ : MSOFormula Γ m (k + 1))
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    φ.allSO.Realize xs Xs ↔ ∀ X : Set (List Γ), φ.Realize xs (Fin.cons X Xs) := by
  simp only [allSO, realize_not, realize_exSO, not_exists, not_not]

theorem MSOFormula.realize_bigOr {Γ : Type*} {m k : ℕ} (l : List (MSOFormula Γ m k))
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.bigOr l).Realize xs Xs ↔ ∃ φ ∈ l, φ.Realize xs Xs := by
  induction l with
  | nil => simp [bigOr]
  | cons φ tl ih =>
    simp only [bigOr, List.foldr_cons, realize_or, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

theorem MSOFormula.realize_bigAnd {Γ : Type*} {m k : ℕ} (l : List (MSOFormula Γ m k))
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.bigAnd l).Realize xs Xs ↔ ∀ φ ∈ l, φ.Realize xs Xs := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ tl ih =>
    simp only [bigAnd, List.foldr_cons, realize_and, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem MSOFormula.realize_finOr {Γ : Type*} {m k n : ℕ} (f : Fin n → MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.finOr f).Realize xs Xs ↔ ∃ i : Fin n, (f i).Realize xs Xs := by
  rw [finOr, realize_bigOr]
  simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and]

theorem MSOFormula.realize_finAnd {Γ : Type*} {m k n : ℕ} (f : Fin n → MSOFormula Γ m k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.finAnd f).Realize xs Xs ↔ ∀ i : Fin n, (f i).Realize xs Xs := by
  rw [finAnd, realize_bigAnd]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Successor formula `S(x_i, x_j) := ⋁_{γ ∈ l} S_γ(x_i, x_j)` (`main.tex:642`). -/
def MSOFormula.anySuccList {Γ : Type*} {m k : ℕ} (l : List Γ) (i j : Fin m) : MSOFormula Γ m k :=
  MSOFormula.bigOr (l.map fun γ => .succ γ i j)

theorem MSOFormula.realize_anySuccList {Γ : Type*} {m k : ℕ} (l : List Γ) (i j : Fin m)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.anySuccList l i j).Realize xs Xs ↔ ∃ γ ∈ l, xs j = xs i ++ [γ] := by
  rw [anySuccList, realize_bigOr]
  simp only [List.mem_map, exists_exists_and_eq_and, realize_succ]

/-- The prefix MSO formula from `main.tex:644`:
`∀ X, (x_j ∈ X ∧ ∀ z, ∀ z', (S(z, z') ∧ z' ∈ X) → z ∈ X) → x_i ∈ X`. -/
def MSOFormula.prefixFormulaList {Γ : Type*} {m k : ℕ} (l : List Γ) (i j : Fin m) :
    MSOFormula Γ m k :=
  MSOFormula.allSO <|
    MSOFormula.imp
      ((MSOFormula.mem j 0).and <|
        MSOFormula.allFO <|
          MSOFormula.allFO <|
            MSOFormula.imp
              ((MSOFormula.anySuccList l 1 0).and (MSOFormula.mem 0 0))
              (MSOFormula.mem 1 0))
      (MSOFormula.mem i 0)

/-- Correctness of the prefix formula from `main.tex:644` when `l` enumerates `Γ`:
`prefixFormulaList l i j` holds iff `xs i` is a prefix of `xs j`. -/
theorem MSOFormula.prefixFormulaList_realize {Γ : Type*} {m k : ℕ} {l : List Γ}
    (hl : ∀ γ : Γ, γ ∈ l) (i j : Fin m)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.prefixFormulaList l i j).Realize xs Xs ↔ xs i <+: xs j := by
  simp only [prefixFormulaList, realize_allSO, realize_imp, realize_and, realize_mem,
    realize_allFO, realize_anySuccList, Fin.cons_zero]
  constructor
  · intro h
    refine h {u : List Γ | u <+: xs j} ⟨List.prefix_refl (xs j), ?_⟩
    intro z z' ⟨⟨γ, _, hzz'⟩, hz'⟩
    have hzz'' : z' = z ++ [γ] := by simpa using hzz'
    exact (hzz'' ▸ List.prefix_append z [γ]).trans hz'
  · rintro ⟨w, hw⟩ X ⟨hjX, hclosed⟩
    have hmain : ∀ w : List Γ, xs i ++ w ∈ X → xs i ∈ X := by
      intro w
      induction w using List.reverseRecOn with
      | nil => intro h; simpa using h
      | append_singleton w γ ih =>
        intro h
        apply ih
        rw [← List.append_assoc] at h
        have hstep := hclosed (xs i ++ w) (xs i ++ w ++ [γ]) ⟨⟨γ, hl γ, by simp⟩, h⟩
        simpa using hstep
    exact hmain w (hw ▸ hjX)

/-- MSO formula expressing that `x_i` is the root `[]` (has no predecessor). -/
def MSOFormula.isRootList {Γ : Type*} {m k : ℕ} (l : List Γ) (i : Fin m) : MSOFormula Γ m k :=
  MSOFormula.not (MSOFormula.exFO (MSOFormula.anySuccList l 0 i.succ))

/-- Correctness of `isRootList`: when `l` enumerates `Γ`, `isRootList l i` holds iff `xs i = []`. -/
theorem MSOFormula.isRootList_realize {Γ : Type*} {m k : ℕ} {l : List Γ}
    (hl : ∀ γ : Γ, γ ∈ l) (i : Fin m)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.isRootList l i).Realize xs Xs ↔ xs i = [] := by
  simp only [isRootList, realize_not, realize_exFO, realize_anySuccList, Fin.cons_zero,
    Fin.cons_succ]
  constructor
  · intro h
    cases hu : xs i using List.reverseRecOn with
    | nil => rfl
    | append_singleton u γ =>
      exact False.elim (h ⟨u, γ, hl γ, hu⟩)
  · rintro h ⟨u, γ, _, heq⟩
    rw [h] at heq
    exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil γ []) heq.symm

/-- MSO formula expressing `X ⊆ Y`. -/
def MSOFormula.subsetSO {Γ : Type*} {m k : ℕ} (X Y : Fin k) : MSOFormula Γ m k :=
  MSOFormula.allFO ((MSOFormula.mem 0 X).imp (MSOFormula.mem 0 Y))

/-- Semantics of `subsetSO`: `Xs X ⊆ Xs Y`. -/
@[simp]
theorem MSOFormula.realize_subsetSO {Γ : Type*} {m k : ℕ} (X Y : Fin k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.subsetSO (Γ := Γ) (m := m) X Y).Realize xs Xs ↔ Xs X ⊆ Xs Y := by
  simp only [subsetSO, realize_allFO, realize_imp, realize_mem, Fin.cons_zero, Set.subset_def]

/-- MSO formula expressing `X.Nonempty`. -/
def MSOFormula.nonemptySO {Γ : Type*} {m k : ℕ} (X : Fin k) : MSOFormula Γ m k :=
  MSOFormula.exFO (MSOFormula.mem 0 X)

/-- Semantics of `nonemptySO`: `(Xs X).Nonempty`. -/
@[simp]
theorem MSOFormula.realize_nonemptySO {Γ : Type*} {m k : ℕ} (X : Fin k)
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.nonemptySO (Γ := Γ) (m := m) X).Realize xs Xs ↔ (Xs X).Nonempty := by
  simp only [nonemptySO, realize_exFO, realize_mem, Fin.cons_zero, Set.Nonempty]

/-! ### Encoding valuations as infinite trees and translating MSO to `NPTA` -/

/-- Node label alphabet for encoding `m` first-order and `k` second-order variables. -/
abbrev MSOLabel (m k : ℕ) := (Fin m → Bool) × (Fin k → Bool)

/-- An infinite tree `t : InfTree Γ (MSOLabel m k)` encodes the valuation `(xs, Xs)` when each
first-order channel `i` holds `true` at the unique node `xs i`, and each second-order channel `j`
is the indicator function of `Xs j`. -/
def TreeEncodes {Γ : Type*} {m k : ℕ} (t : InfTree Γ (MSOLabel m k))
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) : Prop :=
  (∀ i u, (t u).1 i = true ↔ u = xs i) ∧ (∀ j u, (t u).2 j = true ↔ u ∈ Xs j)

private theorem exists_treeEncodes {Γ : Type*} {m k : ℕ}
    (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    ∃ t : InfTree Γ (MSOLabel m k), TreeEncodes t xs Xs := by
  classical
  refine ⟨fun u => (fun i => decide (u = xs i), fun j => decide (u ∈ Xs j)), ?_, ?_⟩
  · intro i u; simp
  · intro j u; simp

/-- One-state safety `NPTA` enforcing a local Boolean predicate `P : A → Bool` at every node. -/
private def safetyNPTA {Γ A : Type*} (P : A → Bool) : NPTA Γ A 1 1 where
  init := {⟨0, Nat.zero_lt_one⟩}
  trans _ a _ := P a
  prio _ := ⟨0, Nat.zero_lt_one⟩

private theorem safetyNPTA_accepts_iff {Γ A : Type*} (P : A → Bool) (t : InfTree Γ A) :
    (safetyNPTA P).Accepts t ↔ ∀ u : List Γ, P (t u) = true := by
  constructor
  · rintro ⟨ρ, ⟨_, hstep⟩, _⟩ u
    exact hstep u
  · intro h
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ⟨Finset.mem_singleton_self _, fun u => h u⟩, fun π => ?_⟩
    exact ⟨⟨0, Nat.zero_lt_one⟩, ⟨fun k => ⟨k, le_refl k, rfl⟩, 0, fun _ _ => le_refl _⟩, rfl⟩

/-- 2-state `NPTA` for the atomic successor relation `S_γ(x_i, x_j)`. -/
private def succNPTA {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {m k : ℕ} (γ : Γ) (i j : Fin m) :
    NPTA Γ (MSOLabel m k) 2 1 where
  init := {⟨0, by decide⟩}
  trans q lbl δ :=
    decide (lbl.1 j = decide (q = ⟨1, by decide⟩)) &&
      decide (∀ γ' : Γ, δ γ' =
        if lbl.1 i && decide (γ' = γ) then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  prio _ := ⟨0, Nat.zero_lt_one⟩

private theorem succNPTA_accepts_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {m k : ℕ}
    (γ : Γ) (i j : Fin m) {t : InfTree Γ (MSOLabel m k)}
    {xs : Fin m → List Γ} {Xs : Fin k → Set (List Γ)} (henc : TreeEncodes t xs Xs) :
    (succNPTA γ i j).Accepts t ↔ xs j = xs i ++ [γ] := by
  constructor
  · rintro ⟨ρ, ⟨hρ0, hρstep⟩, _⟩
    have hρ0_eq : ρ [] = ⟨0, by decide⟩ := Finset.mem_singleton.mp hρ0
    have hρ_char : ∀ u : List Γ,
        ρ u = if u = xs i ++ [γ] then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        have hne : ([] : List Γ) ≠ xs i ++ [γ] :=
          (List.append_ne_nil_of_right_ne_nil (xs i) (List.cons_ne_nil γ [])).symm
        simp only [hne, ↓reduceIte, hρ0_eq]
      | append_singleton u γ' _ =>
        have hst := hρstep u
        dsimp only [succNPTA] at hst
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
        have hchild := hst.2 γ'
        rw [hchild]
        by_cases hcond : u = xs i ∧ γ' = γ
        · rcases hcond with ⟨rfl, rfl⟩
          have hi : (t (xs i)).1 i = true := (henc.1 i (xs i)).mpr rfl
          simp [hi]
        · have hne : u ++ [γ'] ≠ xs i ++ [γ] := by
            intro heq
            have h1 := List.append_inj_left' heq rfl
            have h2 := List.append_inj_right' heq rfl
            exact hcond ⟨h1, (List.cons.inj h2).1⟩
          have hnot : ¬ ((t u).1 i = true ∧ γ' = γ) := fun ⟨h1, h2⟩ =>
            hcond ⟨(henc.1 i u).mp h1, h2⟩
          simp [hne, hnot]
    have hstj := hρstep (xs j)
    dsimp only [succNPTA] at hstj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstj
    have hj_true : (t (xs j)).1 j = true := (henc.1 j (xs j)).mpr rfl
    have hq1 : ρ (xs j) = ⟨1, by decide⟩ := by
      have h1 := hstj.1
      rw [hj_true] at h1
      exact of_decide_eq_true h1.symm
    rw [hρ_char (xs j)] at hq1
    by_contra hne
    simp only [hne, ↓reduceIte] at hq1
    cases hq1
  · intro hxs
    classical
    let ρ : List Γ → Fin 2 := fun u =>
      if u = xs i ++ [γ] then ⟨1, by decide⟩ else ⟨0, by decide⟩
    refine ⟨ρ, ⟨?_, fun u => ?_⟩, fun π => ?_⟩
    · have hne : ([] : List Γ) ≠ xs i ++ [γ] :=
        (List.append_ne_nil_of_right_ne_nil (xs i) (List.cons_ne_nil γ [])).symm
      simp only [succNPTA, ρ, hne, ↓reduceIte, Finset.mem_singleton]
    · dsimp only [succNPTA]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · by_cases hu : u = xs i ++ [γ]
        · have hj : (t u).1 j = true := (henc.1 j u).mpr (hu.trans hxs.symm)
          rw [hj]; simp [ρ, hu]
        · have hj : (t u).1 j = false := by
            cases hbj : (t u).1 j
            · rfl
            · exact (hu (((henc.1 j u).mp hbj).trans hxs)).elim
          rw [hj]; simp [ρ, hu]
      · intro γ'
        dsimp only [ρ]
        by_cases hcond : u = xs i ∧ γ' = γ
        · rcases hcond with ⟨rfl, rfl⟩
          have hi : (t (xs i)).1 i = true := (henc.1 i (xs i)).mpr rfl
          simp [hi]
        · have hne : u ++ [γ'] ≠ xs i ++ [γ] := by
            intro heq
            have h1 := List.append_inj_left' heq rfl
            have h2 := List.append_inj_right' heq rfl
            exact hcond ⟨h1, (List.cons.inj h2).1⟩
          have hnot : ¬ ((t u).1 i = true ∧ γ' = γ) := fun ⟨h1, h2⟩ =>
            hcond ⟨(henc.1 i u).mp h1, h2⟩
          simp [hne, hnot]
    · exact ⟨⟨0, Nat.zero_lt_one⟩, ⟨fun k => ⟨k, le_refl k, rfl⟩, 0, fun _ _ => le_refl _⟩, rfl⟩

/-- 2-state parity tree automaton accepting `s : InfTree Γ Bool` iff there is a unique node
`u : List Γ` with `s u = true`. -/
private def singletonNPTA (Γ : Type*) [Fintype Γ] [DecidableEq Γ] : NPTA Γ Bool 2 2 where
  init := {⟨0, by decide⟩}
  trans q b δ :=
    if q = ⟨1, by decide⟩ then
      (!b) && decide (∀ γ : Γ, δ γ = ⟨1, by decide⟩)
    else if b then
      decide (∀ γ : Γ, δ γ = ⟨1, by decide⟩)
    else
      decide (∃ γ₀ : Γ, δ γ₀ = ⟨0, by decide⟩ ∧ ∀ γ : Γ, γ ≠ γ₀ → δ γ = ⟨1, by decide⟩)
  prio q := if q = ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩

private theorem singletonNPTA_state1_all_false {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {s : InfTree Γ Bool} {ρ : List Γ → Fin 2} (hrun : (singletonNPTA Γ).IsRun s ρ)
    {u : List Γ} (hq : ρ u = ⟨1, by decide⟩) (v : List Γ) :
    ρ (u ++ v) = ⟨1, by decide⟩ ∧ s (u ++ v) = false := by
  induction v using List.reverseRecOn with
  | nil =>
    have hst := hrun.2 u
    dsimp only [singletonNPTA] at hst
    rw [hq] at hst
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    simpa [hq] using hst.1
  | append_singleton v γ ih =>
    have hst := hrun.2 (u ++ v)
    dsimp only [singletonNPTA] at hst
    rw [ih.1] at hst
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
    have hnext : ρ (u ++ (v ++ [γ])) = ⟨1, by decide⟩ := by
      rw [← List.append_assoc]; exact hst.2 γ
    have hst2 := hrun.2 (u ++ (v ++ [γ]))
    dsimp only [singletonNPTA] at hst2
    rw [hnext] at hst2
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst2
    exact ⟨hnext, hst2.1⟩

private theorem singletonNPTA_unique_from_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {s : InfTree Γ Bool} {ρ : List Γ → Fin 2} (hrun : (singletonNPTA Γ).IsRun s ρ) :
    ∀ (v₁ : List Γ) (u v₂ : List Γ), ρ u = ⟨0, by decide⟩ →
      s (u ++ v₁) = true → s (u ++ v₂) = true → v₁ = v₂ := by
  intro v₁
  induction v₁ with
  | nil =>
    intro u v₂ hq h1 h2
    simp only [List.append_nil] at h1
    cases v₂ with
    | nil => rfl
    | cons γ v₂' =>
      have hst := hrun.2 u
      dsimp only [singletonNPTA] at hst
      rw [hq, h1] at hst
      simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte,
        decide_eq_true_eq] at hst
      have hfalse := (singletonNPTA_state1_all_false hrun (hst γ) v₂').2
      have heq : u ++ γ :: v₂' = (u ++ [γ]) ++ v₂' := by simp
      rw [heq, hfalse] at h2
      cases h2
  | cons γ₁ v₁' ih =>
    intro u v₂ hq h1 h2
    have hsu_false : s u = false := by
      cases hsu : s u
      · rfl
      · have hst := hrun.2 u
        dsimp only [singletonNPTA] at hst
        rw [hq, hsu] at hst
        simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte,
          decide_eq_true_eq] at hst
        have hfalse := (singletonNPTA_state1_all_false hrun (hst γ₁) v₁').2
        have heq : u ++ γ₁ :: v₁' = (u ++ [γ₁]) ++ v₁' := by simp
        rw [heq, hfalse] at h1
        cases h1
    have hst := hrun.2 u
    dsimp only [singletonNPTA] at hst
    rw [hq, hsu_false] at hst
    simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte,
      Bool.false_eq_true, decide_eq_true_eq] at hst
    rcases hst with ⟨γ₀, hγ₀0, hγ₀1⟩
    have hγ₁_eq : γ₁ = γ₀ := by
      by_contra hne
      have hfalse := (singletonNPTA_state1_all_false hrun (hγ₀1 γ₁ hne) v₁').2
      have heq : u ++ γ₁ :: v₁' = (u ++ [γ₁]) ++ v₁' := by simp
      rw [heq, hfalse] at h1
      cases h1
    cases v₂ with
    | nil =>
      simp only [List.append_nil] at h2
      rw [hsu_false] at h2; cases h2
    | cons γ₂ v₂' =>
      have hγ₂_eq : γ₂ = γ₀ := by
        by_contra hne
        have hfalse := (singletonNPTA_state1_all_false hrun (hγ₀1 γ₂ hne) v₂').2
        have heq : u ++ γ₂ :: v₂' = (u ++ [γ₂]) ++ v₂' := by simp
        rw [heq, hfalse] at h2
        cases h2
      subst γ₁; subst γ₂
      have h1' : s ((u ++ [γ₀]) ++ v₁') = true := by simpa using h1
      have h2' : s ((u ++ [γ₀]) ++ v₂') = true := by simpa using h2
      exact congrArg (List.cons γ₀) (ih (u ++ [γ₀]) v₂' hγ₀0 h1' h2')

private theorem branchPrefix_len {Γ : Type*} (π : ℕ → Γ) (k : ℕ) :
    (branchPrefix π k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [branchPrefix_succ, ih]

private theorem singletonNPTA_accepts_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (s : InfTree Γ Bool) :
    (singletonNPTA Γ).Accepts s ↔ ∃! u : List Γ, s u = true := by
  constructor
  · rintro ⟨ρ, hrun, hacc⟩
    have hρ0 : ρ [] = ⟨0, by decide⟩ := Finset.mem_singleton.mp hrun.1
    have hex : ∃ u : List Γ, s u = true := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ u, s u = false := fun u => Bool.eq_false_iff.mpr (hnone u)
      have hstep0 : ∀ u, ρ u = ⟨0, by decide⟩ → ∃ γ : Γ, ρ (u ++ [γ]) = ⟨0, by decide⟩ := by
        intro u hq
        have hst := hrun.2 u
        dsimp only [singletonNPTA] at hst
        rw [hq, hall u] at hst
        simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte,
          Bool.false_eq_true, decide_eq_true_eq] at hst
        rcases hst with ⟨γ₀, hγ₀, _⟩
        exact ⟨γ₀, hγ₀⟩
      let build : ℕ → {u : List Γ // ρ u = ⟨0, by decide⟩} := fun k =>
        Nat.rec ⟨[], hρ0⟩
          (fun _ prev => ⟨prev.1 ++ [(hstep0 prev.1 prev.2).choose],
            (hstep0 prev.1 prev.2).choose_spec⟩) k
      let π : ℕ → Γ := fun k => (hstep0 (build k).1 (build k).2).choose
      have hpref : ∀ k, branchPrefix π k = (build k).1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [branchPrefix_succ, ih]
      rcases hacc π with ⟨c, hc_max, hc_even⟩
      have hconst : ∀ k, (singletonNPTA Γ).prio (ρ (branchPrefix π k)) = ⟨1, by decide⟩ := by
        intro k
        rw [hpref k, (build k).2]
        rfl
      rcases hc_max.2 with ⟨N, hN⟩
      have hc_ge : (1 : ℕ) ≤ c.val := by
        have hle := hN N (le_refl N)
        rw [hconst N] at hle
        exact hle
      have hc_le : c.val < 2 := c.isLt
      omega
    rcases hex with ⟨u₀, hu₀⟩
    refine ⟨u₀, hu₀, fun u hu => ?_⟩
    exact singletonNPTA_unique_from_zero hrun u [] u₀ hρ0 hu hu₀
  · rintro ⟨u₀, hu₀, huniq⟩
    classical
    let ρ : List Γ → Fin 2 := fun u => if u <+: u₀ then ⟨0, by decide⟩ else ⟨1, by decide⟩
    refine ⟨ρ, ⟨?_, fun u => ?_⟩, fun π => ?_⟩
    · simp only [singletonNPTA, ρ, List.nil_prefix, ↓reduceIte, Finset.mem_singleton]
    · dsimp only [singletonNPTA]
      by_cases hpre : u <+: u₀
      · have hq0 : ρ u = ⟨0, by decide⟩ := by simp [ρ, hpre]
        rw [hq0]
        simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
        by_cases heq : u = u₀
        · subst heq
          simp only [hu₀, ↓reduceIte, decide_eq_true_eq]
          intro γ
          have hnot : ¬ (u ++ [γ] <+: u) := fun hp => by
            have := hp.length_le; simp at this
          simp [ρ, hnot]
        · have hsf : s u = false := by
            cases hsu : s u
            · rfl
            · exact (heq (huniq u hsu)).elim
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          rcases hpre with ⟨rest, hrest⟩
          cases rest with
          | nil => exact (heq (by simpa using hrest)).elim
          | cons γ₀ tl =>
            refine ⟨γ₀, ?_, fun γ hne => ?_⟩
            · have hp0 : u ++ [γ₀] <+: u₀ := ⟨tl, by simp [← hrest]⟩
              simp [ρ, hp0]
            · have hnot : ¬ (u ++ [γ] <+: u₀) := by
                rintro ⟨tl', htl'⟩
                rw [← hrest] at htl'
                simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
                  List.cons.injEq] at htl'
                exact hne htl'.1
              simp [ρ, hnot]
      · have hq1 : ρ u = ⟨1, by decide⟩ := by simp [ρ, hpre]
        rw [hq1]
        simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        constructor
        · cases hsu : s u
          · rfl
          · exact (hpre ((huniq u hsu) ▸ List.prefix_refl u₀)).elim
        · intro γ
          have hnot : ¬ (u ++ [γ] <+: u₀) := fun hp =>
            hpre ((List.prefix_append u [γ]).trans hp)
          simp [ρ, hnot]
    · refine ⟨⟨0, by decide⟩, ⟨fun k => ?_, u₀.length + 1, fun m hm => ?_⟩, rfl⟩
      · refine ⟨max k (u₀.length + 1), le_max_left _ _, ?_⟩
        have hnot : ¬ (branchPrefix π (max k (u₀.length + 1)) <+: u₀) := fun hp => by
          have hlen := hp.length_le
          rw [branchPrefix_len] at hlen
          omega
        simp [ρ, singletonNPTA, hnot]
      · have hnot : ¬ (branchPrefix π m <+: u₀) := fun hp => by
          have hlen := hp.length_le
          rw [branchPrefix_len] at hlen
          omega
        simp [ρ, singletonNPTA, hnot]

/-- Computable translation from `MSOFormula Γ m k` to an equivalent nondeterministic parity tree
automaton over `MSOLabel m k`. -/
def msoToNPTA {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    ∀ {m k : ℕ}, MSOFormula Γ m k → Σ (n d : ℕ), NPTA Γ (MSOLabel m k) n d
  | _, _, .eq i j => ⟨1, 1, safetyNPTA (fun lbl => decide (lbl.1 i = lbl.1 j))⟩
  | _, _, .succ γ i j => ⟨2, 1, succNPTA γ i j⟩
  | _, _, .mem i X => ⟨1, 1, safetyNPTA (fun lbl => !(lbl.1 i) || lbl.2 X)⟩
  | _, _, .falsum => ⟨0, 1, NPTA.empty Γ (MSOLabel _ _)⟩
  | _, _, .imp φ ψ =>
      let M₁ := msoToNPTA φ
      let M₂ := msoToNPTA ψ
      let C₁ := M₁.2.2.complement
      ⟨C₁.1 + M₂.1, max C₁.2.1 M₂.2.1, C₁.2.2.union M₂.2.2⟩
  | _, _, .exFO φ =>
      let M := msoToNPTA φ
      let M' := M.2.2.comap (fun p : MSOLabel _ _ × Bool => (Fin.cons p.2 p.1.1, p.1.2))
      let S := (singletonNPTA Γ).comap Prod.snd
      let I := M'.inter S
      ⟨I.1, I.2.1, I.2.2.project⟩
  | _, _, .exSO φ =>
      let M := msoToNPTA φ
      let M' := M.2.2.comap (fun p : MSOLabel _ _ × Bool => (p.1.1, Fin.cons p.2 p.1.2))
      ⟨M.1, M.2.1, M'.project⟩

/-- Correctness of `msoToNPTA`: on any tree `t` encoding `(xs, Xs)`, `(msoToNPTA φ).2.2` accepts
`t` iff `φ.Realize xs Xs`. -/
theorem msoToNPTA_accepts_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    ∀ {m k : ℕ} (φ : MSOFormula Γ m k) {t : InfTree Γ (MSOLabel m k)}
      {xs : Fin m → List Γ} {Xs : Fin k → Set (List Γ)},
      TreeEncodes t xs Xs → ((msoToNPTA φ).2.2.Accepts t ↔ φ.Realize xs Xs)
  | _, _, .eq i j, t, xs, Xs, henc => by
      dsimp only [msoToNPTA]
      rw [safetyNPTA_accepts_iff, MSOFormula.realize_eq]
      constructor
      · intro h
        have hi := h (xs i)
        simp only [decide_eq_true_eq] at hi
        have htrue : (t (xs i)).1 i = true := (henc.1 i (xs i)).mpr rfl
        rw [htrue] at hi
        exact (henc.1 j (xs i)).mp hi.symm
      · intro heq u
        simp only [decide_eq_true_eq]
        cases hbi : (t u).1 i
        · cases hbj : (t u).1 j
          · rfl
          · have : (t u).1 i = true := (henc.1 i u).mpr (((henc.1 j u).mp hbj).trans heq.symm)
            rw [this] at hbi; cases hbi
        · exact ((henc.1 j u).mpr (((henc.1 i u).mp hbi).trans heq)).symm
  | _, _, .succ γ i j, t, xs, Xs, henc => by
      dsimp only [msoToNPTA]
      exact succNPTA_accepts_iff γ i j henc
  | _, _, .mem i X, t, xs, Xs, henc => by
      dsimp only [msoToNPTA]
      rw [safetyNPTA_accepts_iff, MSOFormula.realize_mem]
      constructor
      · intro h
        have hi := h (xs i)
        have htrue : (t (xs i)).1 i = true := (henc.1 i (xs i)).mpr rfl
        rw [htrue] at hi
        exact (henc.2 X (xs i)).mp (by simpa using hi)
      · intro hmem u
        cases hbi : (t u).1 i
        · simp
        · have hu : u = xs i := (henc.1 i u).mp hbi
          have hX : (t u).2 X = true := (henc.2 X u).mpr (hu ▸ hmem)
          simp [hX]
  | _, _, .falsum, t, xs, Xs, _ => by
      dsimp only [msoToNPTA]
      rw [MSOFormula.realize_falsum]
      exact ⟨NPTA.empty_not_accepts t, False.elim⟩
  | _, _, .imp φ ψ, t, xs, Xs, henc => by
      dsimp only [msoToNPTA]
      rw [NPTA.union_accepts_iff, NPTA.complement_accepts_iff,
        msoToNPTA_accepts_iff φ henc, msoToNPTA_accepts_iff ψ henc, MSOFormula.realize_imp]
      tauto
  | _, _, .exFO φ, t, xs, Xs, henc => by
      dsimp only [msoToNPTA]
      rw [NPTA.project_accepts_iff, MSOFormula.realize_exFO]
      constructor
      · rintro ⟨s, hs⟩
        rw [NPTA.inter_accepts_iff, NPTA.comap_accepts_iff, NPTA.comap_accepts_iff] at hs
        have hsing : ∃! u : List Γ, s u = true := (singletonNPTA_accepts_iff s).mp hs.2
        rcases hsing with ⟨x, hx, huniq⟩
        refine ⟨x, (msoToNPTA_accepts_iff φ (t := fun u => (Fin.cons (s u) (t u).1, (t u).2))
          (xs := Fin.cons x xs) (Xs := Xs) ?_).mp hs.1⟩
        refine ⟨fun i u => ?_, henc.2⟩
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          exact ⟨huniq u, fun hu => hu ▸ hx⟩
        · intro i'
          simp only [Fin.cons_succ]
          exact henc.1 i' u
      · rintro ⟨x, hx⟩
        classical
        let s : InfTree Γ Bool := fun u => decide (u = x)
        refine ⟨s, ?_⟩
        rw [NPTA.inter_accepts_iff, NPTA.comap_accepts_iff, NPTA.comap_accepts_iff]
        refine ⟨(msoToNPTA_accepts_iff φ (t := fun u => (Fin.cons (s u) (t u).1, (t u).2))
          (xs := Fin.cons x xs) (Xs := Xs) ?_).mpr hx,
          (singletonNPTA_accepts_iff s).mpr ⟨x, by simp [s], fun u hu => by simpa [s] using hu⟩⟩
        refine ⟨fun i u => ?_, henc.2⟩
        refine Fin.cases ?_ ?_ i
        · simp [s]
        · intro i'; simp only [Fin.cons_succ]; exact henc.1 i' u
  | _, _, .exSO φ, t, xs, Xs, henc => by
      dsimp only [msoToNPTA]
      rw [NPTA.project_accepts_iff, MSOFormula.realize_exSO]
      constructor
      · rintro ⟨s, hs⟩
        rw [NPTA.comap_accepts_iff] at hs
        let X : Set (List Γ) := {u | s u = true}
        refine ⟨X, (msoToNPTA_accepts_iff φ (t := fun u => ((t u).1, Fin.cons (s u) (t u).2))
          (xs := xs) (Xs := Fin.cons X Xs) ?_).mp hs⟩
        refine ⟨henc.1, fun j u => ?_⟩
        refine Fin.cases ?_ ?_ j
        · simp [X]
        · intro j'; simp only [Fin.cons_succ]; exact henc.2 j' u
      · rintro ⟨X, hX⟩
        classical
        let s : InfTree Γ Bool := fun u => decide (u ∈ X)
        refine ⟨s, ?_⟩
        rw [NPTA.comap_accepts_iff]
        refine (msoToNPTA_accepts_iff φ (t := fun u => ((t u).1, Fin.cons (s u) (t u).2))
          (xs := xs) (Xs := Fin.cons X Xs) ?_).mpr hX
        refine ⟨henc.1, fun j u => ?_⟩
        refine Fin.cases ?_ ?_ j
        · simp [s]
        · intro j'; simp only [Fin.cons_succ]; exact henc.2 j' u

/-! ### Theorem 8: Rabin's Tree Theorem -/

/-- Computable decision procedure for satisfiability of an MSO formula `φ(X₁, ..., Xₖ)` over the
infinite `Γ`-tree (**Theorem 8**, part 1). -/
def decideMSOSat {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    (φ : MSOFormula Γ 0 k) : Bool :=
  (msoToNPTA φ).2.2.decideNonempty

/-- **Theorem 8, Part 1 (Decidability)**: `decideMSOSat φ = true` iff there
exist subsets `X₁, ..., Xₖ ⊆ Γ*` realizing `φ`. -/
theorem decideMSOSat_eq_true_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    (φ : MSOFormula Γ 0 k) :
    decideMSOSat φ = true ↔ ∃ Xs : Fin k → Set (List Γ), φ.Realize Fin.elim0 Xs := by
  dsimp only [decideMSOSat]
  rw [NPTA.decideNonempty_eq_true_iff]
  constructor
  · rintro ⟨t, ht⟩
    let Xs : Fin k → Set (List Γ) := fun j => {u | (t u).2 j = true}
    refine ⟨Xs, (msoToNPTA_accepts_iff φ ?_).mp ht⟩
    exact ⟨fun i => Fin.elim0 i, fun j u => Iff.rfl⟩
  · rintro ⟨Xs, hXs⟩
    rcases exists_treeEncodes Fin.elim0 Xs with ⟨t, henc⟩
    exact ⟨t, (msoToNPTA_accepts_iff φ henc).mpr hXs⟩

/-- Computable `Decidable` instance for MSO satisfiability over the infinite `Γ`-tree. -/
@[instance_reducible]
def instDecidableMSOSat {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    (φ : MSOFormula Γ 0 k) :
    Decidable (∃ Xs : Fin k → Set (List Γ), φ.Realize Fin.elim0 Xs) :=
  decidable_of_iff (decideMSOSat φ = true) (decideMSOSat_eq_true_iff φ)

/-- **Theorem 8, Part 2 (Regular Model Property)**: every satisfiable MSO
formula `φ(X₁, ..., Xₖ)` over a finite branching alphabet `Γ` is realized by a tuple of regular
languages `P₁, ..., Pₖ ⊆ Γ*`. -/
theorem exists_regular_model_of_satisfiable {Γ : Type*} [Finite Γ] {k : ℕ}
    (φ : MSOFormula Γ 0 k)
    (hsat : ∃ Xs : Fin k → Set (List Γ), φ.Realize Fin.elim0 Xs) :
    ∃ Ps : Fin k → Language Γ,
      (∀ j : Fin k, (Ps j).IsRegular) ∧
        φ.Realize Fin.elim0 (fun j => (Ps j : Set (List Γ))) := by
  classical
  let _ := Fintype.ofFinite Γ
  have hne : ∃ t : InfTree Γ (MSOLabel 0 k), (msoToNPTA φ).2.2.Accepts t := by
    rcases hsat with ⟨Xs, hXs⟩
    rcases exists_treeEncodes Fin.elim0 Xs with ⟨t, henc⟩
    exact ⟨t, (msoToNPTA_accepts_iff φ henc).mpr hXs⟩
  rcases NPTA.exists_mooreModel_of_nonempty (msoToNPTA φ).2.2 hne with ⟨T, hT⟩
  refine ⟨fun j => {u : List Γ | (T.tree u).2 j = true},
    fun j => T.isRegular_pred (fun p => p.2 j), ?_⟩
  exact (msoToNPTA_accepts_iff φ (t := T.tree) (xs := Fin.elim0)
    (Xs := fun j => {u : List Γ | (T.tree u).2 j = true})
    ⟨fun i => Fin.elim0 i, fun j u => Iff.rfl⟩).mp hT

/-- Computable binary encoding of `Fin k → Bool` into `ℕ`. -/
private def boolVecToNat : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * boolVecToNat (fun i => f i.succ)

private theorem boolVecToNat_injective : ∀ {k : ℕ}, Function.Injective (boolVecToNat (k := k))
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, f, g, h => by
      dsimp only [boolVecToNat] at h
      have h0 : f 0 = g 0 := by
        cases hf : f 0 <;> cases hg : g 0 <;>
          simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at h <;> first | rfl | omega
      have htail : boolVecToNat (fun i : Fin k => f i.succ) =
          boolVecToNat (fun i : Fin k => g i.succ) := by
        cases hf : f 0 <;> cases hg : g 0 <;>
          simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at h h0 <;> omega
      have hsucc := boolVecToNat_injective htail
      funext i
      refine Fin.cases h0 (fun j => congrFun hsucc j) i

@[instance_reducible]
private def msoLabel0LinearOrder (k : ℕ) : LinearOrder (MSOLabel 0 k) :=
  LinearOrder.lift' (fun p : MSOLabel 0 k => boolVecToNat p.2) fun p q h => by
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · exact boolVecToNat_injective h

/-- **Theorem 8, Part 2 (Effective Regular Model Construction)**: given a
linearly ordered finite branching alphabet `Γ`, computably constructs finite `DFA`s recognizing
regular languages `P₁, ..., Pₖ ⊆ Γ*` realizing `φ` whenever `φ` is satisfiable. -/
def constructRegularModel {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [LinearOrder Γ] {k : ℕ}
    (φ : MSOFormula Γ 0 k) : Option (Σ m : ℕ, Fin k → DFA Γ (Fin m)) :=
  let _ : LinearOrder (MSOLabel 0 k) := msoLabel0LinearOrder k
  let res := msoToNPTA φ
  res.2.2.extractMooreModel.map fun T => ⟨res.1, fun j => T.toDFA (fun p => p.2 j)⟩

/-- Soundness and completeness of `constructRegularModel`: whenever `φ` is satisfiable,
`constructRegularModel φ` returns `some ⟨m, Ds⟩` whose recognized regular languages realize `φ`. -/
theorem constructRegularModel_spec {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [LinearOrder Γ]
    {k : ℕ} (φ : MSOFormula Γ 0 k)
    (hsat : ∃ Xs : Fin k → Set (List Γ), φ.Realize Fin.elim0 Xs) :
    ∃ (m : ℕ) (Ds : Fin k → DFA Γ (Fin m)),
      constructRegularModel φ = some ⟨m, Ds⟩ ∧
        (∀ j : Fin k, (Ds j).accepts.IsRegular) ∧
        φ.Realize Fin.elim0 (fun j => ((Ds j).accepts : Set (List Γ))) := by
  let _ : LinearOrder (MSOLabel 0 k) := msoLabel0LinearOrder k
  have hne : ∃ t : InfTree Γ (MSOLabel 0 k), (msoToNPTA φ).2.2.Accepts t := by
    rcases hsat with ⟨Xs, hXs⟩
    rcases exists_treeEncodes Fin.elim0 Xs with ⟨t, henc⟩
    exact ⟨t, (msoToNPTA_accepts_iff φ henc).mpr hXs⟩
  rcases NPTA.extractMooreModel_accepts (msoToNPTA φ).2.2 hne with ⟨T, hText, hTacc⟩
  refine ⟨(msoToNPTA φ).1, fun j => T.toDFA (fun p => p.2 j), ?_,
    fun j => ⟨Fin (msoToNPTA φ).1, inferInstance, T.toDFA (fun p => p.2 j), rfl⟩, ?_⟩
  · dsimp only [constructRegularModel]
    rw [hText]
    rfl
  · exact (msoToNPTA_accepts_iff φ (t := T.tree) (xs := Fin.elim0)
      (Xs := fun j => ((T.toDFA (fun p => p.2 j)).accepts : Set (List Γ)))
      ⟨fun i => Fin.elim0 i, fun j u => (T.mem_toDFA_accepts (fun p => p.2 j) u).symm⟩).mp hTacc

end

end Papers.arxiv_2401_06596
