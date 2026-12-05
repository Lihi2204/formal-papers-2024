module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Nechesov, "Functional variant of
   Polynomial Analogue of Gandy's Fixed Point Theorem", arXiv:2407.02515 (v1),
   https://arxiv.org/abs/2407.02515v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.GNFSystem.Basic
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.HereditaryList
public import Mathlib.ModelTheory.Semantics

/-!
# GNF-Systems, Partial Function Extensions, and Strict Term Semantics

Paper-level namespace aliases, 1-to-1 statement recall, and `GNFSystem` / `IsPolyGNFSystem`
structures for Andrey Nechesov's *Functional variant of Polynomial Analogue of Gandy's Fixed Point
Theorem* (`arXiv:2407.02515v1`), delegating the general GNF-system syntax, partial function
extension ordering, strict term evaluation, and linear hereditary list encoding bounds to
`PaperLib.Computability.Complexity.GNFSystem.Basic`.

## Main declarations

- **Signature extension & semantics**: `unaryFunLang`, `withUnaryFuns`, `recSym`, `baseSym`,
  `recStructure`, `strictEvalTerm`, `rawEvalTerm`.
- **Partial function extension ordering**: `partialExtends`, `tupleExtends`, and reflexivity,
  transitivity, and antisymmetry lemmas.
- **GNF term syntax & variable separation**: `HasShallowRecCalls`, `xVars`, `recPairs`,
  `IsGNFTerm`, `toXYTerm`, `xVarIndices`, `yVarIndices`, `recCallTarget`, `realize_toXYTerm`.
- **Polynomial encodings & GNF-system structures**: `encodeFinBits`, `encodeRecCallList`,
  `encodeHWList`, `GNFSystem`, `IsPolyGNFSystem`, and basic encoding/rank/subnode consequences.

## Source correspondence

- `main.tex` lines 30--95:
  superstructure `HW(M)` with distinguished false atom, extension order `f ⊆ g`, term families
  `T_i`, selector functions `γ_i`, reduced term `t^{\overline{y}}(\overline{x}, \overline{y})`,
  variable sets `V_x` and `V_y`, GNF-system tuple, and p-computable GNF-system conditions.

## Formalization Notes

- `main.tex` lines 50--78 omits strictness on `false` in term evaluation; `Defs.lean` separates
  `strictEvalTerm` (used in the repaired monotone fixed-point operator) from `rawEvalTerm`
  (non-strict `Term.realize`, used in `ErrataCounterexample.lean`).
-/

public section

namespace Papers.arxiv_2407_02515

open Computability FirstOrder FirstOrder.Language

universe u v

/-! ### Section 1: Signature Extension and Recursive Function Structures -/

/-- Purely unary-function first-order language with `n` distinguished unary symbols `Fin n`. -/
abbrev unaryFunLang := PaperLib.Computability.unaryFunLang

/-- Extension of a base signature `L₀` by `n` unary recursive function symbols `Fin n`. -/
abbrev withUnaryFuns := @PaperLib.Computability.withUnaryFuns

/-- Embeds a base function symbol `f : L₀.Functions l` into `withUnaryFuns L₀ n`. -/
abbrev baseSym := @PaperLib.Computability.baseSym

/-- The `j`-th unary recursive function symbol in `withUnaryFuns L₀ n`. -/
abbrev recSym := @PaperLib.Computability.recSym

/-- Expands a base `L₀`-structure on `HWList M` by interpreting the `n` recursive unary symbols
`recSym j` via `g j`. -/
abbrev recStructure := @PaperLib.Computability.recStructure

/-- Evaluating a base symbol `baseSym f₀` in `recStructure L₀ g` agrees with `L₀`. -/
lemma recStructure_funMap_base {M : Type*} (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n l : ℕ} (g : Fin n → HWList M → HWList M)
    (f₀ : L₀.Functions l) (xs : Fin l → HWList M) :
    @Structure.funMap (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) l (baseSym f₀) xs =
      Structure.funMap f₀ xs :=
  PaperLib.Computability.recStructure_funMap_base L₀ g f₀ xs

/-- Evaluating a recursive unary symbol `recSym j` in `recStructure L₀ g` applies `g j`. -/
lemma recStructure_funMap_rec {M : Type*} (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n : ℕ} (g : Fin n → HWList M → HWList M)
    (j : Fin n) (xs : Fin 1 → HWList M) :
    @Structure.funMap (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) 1 (recSym j) xs =
      g j (xs 0) :=
  PaperLib.Computability.recStructure_funMap_rec L₀ g j xs

/-- Uninterpreted (non-strict) term evaluation of `t : (withUnaryFuns L₀ n).Term (Fin k)` under
the structure `recStructure L₀ g`. -/
abbrev rawEvalTerm := @PaperLib.Computability.rawEvalTerm

/-- Definitional unfolding of `rawEvalTerm`. -/
lemma rawEvalTerm_def {M : Type*} (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)]
    {n k : ℕ} (g : Fin n → HWList M → HWList M)
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (ws : Fin k → HWList M) :
    rawEvalTerm L₀ g t ws =
      @Term.realize (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) (Fin k) ws t :=
  PaperLib.Computability.rawEvalTerm_def L₀ g t ws

/-! ### Section 2: Partial Extension Ordering `f ⊆ g` -/

/-- Partial-function extension ordering `f ⊆ g` relative to the distinguished false atom
`.atom falseAtom`. -/
abbrev partialExtends := @PaperLib.Computability.partialExtends

/-- Definitional unfolding of `partialExtends`. -/
lemma partialExtends_def {M : Type*} (falseAtom : M) (f g : HWList M → HWList M) :
    partialExtends falseAtom f g = (∀ w : HWList M, f w ≠ .atom falseAtom → g w = f w) :=
  PaperLib.Computability.partialExtends_def falseAtom f g

/-- Equivalence characterization of `partialExtends`. -/
lemma partialExtends_iff {M : Type*} (falseAtom : M)
    (f g : HWList M → HWList M) :
    partialExtends falseAtom f g ↔ ∀ w : HWList M, f w ≠ .atom falseAtom → g w = f w :=
  PaperLib.Computability.partialExtends_iff falseAtom f g

/-- Reflexivity of `partialExtends`. -/
theorem partialExtends_refl {M : Type*} (falseAtom : M) (f : HWList M → HWList M) :
    partialExtends falseAtom f f :=
  PaperLib.Computability.partialExtends_refl falseAtom f

/-- Transitivity of `partialExtends`. -/
theorem partialExtends_trans {M : Type*} (falseAtom : M) {f g h : HWList M → HWList M}
    (hfg : partialExtends falseAtom f g) (hgh : partialExtends falseAtom g h) :
    partialExtends falseAtom f h :=
  PaperLib.Computability.partialExtends_trans falseAtom hfg hgh

/-- Antisymmetry of `partialExtends`. -/
theorem partialExtends_antisymm {M : Type*} (falseAtom : M) {f g : HWList M → HWList M}
    (hfg : partialExtends falseAtom f g) (hgf : partialExtends falseAtom g f) : f = g :=
  PaperLib.Computability.partialExtends_antisymm falseAtom hfg hgf

/-- Pointwise extension ordering on `n`-tuples of functions `Fin n → HWList M → HWList M`. -/
abbrev tupleExtends := @PaperLib.Computability.tupleExtends

/-- Definitional unfolding of `tupleExtends`. -/
lemma tupleExtends_def {M : Type*} (falseAtom : M) {n : ℕ}
    (f g : Fin n → HWList M → HWList M) :
    tupleExtends falseAtom f g = (∀ i : Fin n, partialExtends falseAtom (f i) (g i)) :=
  PaperLib.Computability.tupleExtends_def falseAtom f g

/-- Equivalence characterization of `tupleExtends`. -/
lemma tupleExtends_iff {M : Type*} (falseAtom : M) {n : ℕ}
    (f g : Fin n → HWList M → HWList M) :
    tupleExtends falseAtom f g ↔ ∀ i : Fin n, partialExtends falseAtom (f i) (g i) :=
  PaperLib.Computability.tupleExtends_iff falseAtom f g

/-- Reflexivity of `tupleExtends`. -/
theorem tupleExtends_refl {M : Type*} (falseAtom : M) {n : ℕ}
    (f : Fin n → HWList M → HWList M) : tupleExtends falseAtom f f :=
  PaperLib.Computability.tupleExtends_refl falseAtom f

/-- Transitivity of `tupleExtends`. -/
theorem tupleExtends_trans {M : Type*} (falseAtom : M) {n : ℕ}
    {f g h : Fin n → HWList M → HWList M}
    (hfg : tupleExtends falseAtom f g) (hgh : tupleExtends falseAtom g h) :
    tupleExtends falseAtom f h :=
  PaperLib.Computability.tupleExtends_trans falseAtom hfg hgh

/-- Antisymmetry of `tupleExtends`. -/
theorem tupleExtends_antisymm {M : Type*} (falseAtom : M) {n : ℕ}
    {f g : Fin n → HWList M → HWList M}
    (hfg : tupleExtends falseAtom f g) (hgf : tupleExtends falseAtom g f) : f = g :=
  PaperLib.Computability.tupleExtends_antisymm falseAtom hfg hgf

/-! ### Section 3: GNF Term Syntax, Reduced Term `t^y(x, y)`, and Strict Evaluation -/

/-- GNF Condition 1: every occurrence of `recSym j` in `t` is applied directly to `.var i`. -/
abbrev HasShallowRecCalls := @PaperLib.Computability.HasShallowRecCalls

/-- Simplification of `HasShallowRecCalls` on a variable term. -/
lemma hasShallowRecCalls_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (i : Fin k) : HasShallowRecCalls (L₀ := L₀) (n := n) (.var i) ↔ True :=
  PaperLib.Computability.hasShallowRecCalls_var i

/-- Simplification of `HasShallowRecCalls` on a base function symbol application. -/
lemma hasShallowRecCalls_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    HasShallowRecCalls (.func (baseSym f) ts) ↔ ∀ r, HasShallowRecCalls (ts r) :=
  PaperLib.Computability.hasShallowRecCalls_base f ts

/-- Simplification of `HasShallowRecCalls` on a recursive unary function symbol application. -/
lemma hasShallowRecCalls_rec {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (ts : Fin 1 → (withUnaryFuns L₀ n).Term (Fin k)) :
    HasShallowRecCalls (.func (recSym j) ts) ↔ ∃ i : Fin k, ts 0 = .var i :=
  PaperLib.Computability.hasShallowRecCalls_rec j ts

/-- Set of variable indices occurring outside recursive calls `recSym j (var i)` in `t`. -/
abbrev xVars := @PaperLib.Computability.xVars

/-- Simplification of `xVars` on a variable term. -/
lemma xVars_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} (i : Fin k) :
    xVars (L₀ := L₀) (n := n) (.var i) = {i} :=
  PaperLib.Computability.xVars_var i

/-- Simplification of `xVars` on a base function symbol application. -/
lemma xVars_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    xVars (.func (baseSym f) ts) = Finset.univ.biUnion fun r : Fin l ↦ xVars (ts r) :=
  PaperLib.Computability.xVars_base f ts

/-- Simplification of `xVars` on a shallow recursive call `recSym j (.var i)`. -/
lemma xVars_rec_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (i : Fin k) :
    xVars (.func (recSym (L₀ := L₀) j) ![Term.var i]) = ∅ :=
  PaperLib.Computability.xVars_rec_var j i

/-- Set of pairs `(i, j)` for which `recSym j (var i)` occurs in `t`. -/
abbrev recPairs := @PaperLib.Computability.recPairs

/-- Simplification of `recPairs` on a variable term. -/
lemma recPairs_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} (i : Fin k) :
    recPairs (L₀ := L₀) (n := n) (.var i) = ∅ :=
  PaperLib.Computability.recPairs_var i

/-- Simplification of `recPairs` on a base function symbol application. -/
lemma recPairs_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    recPairs (.func (baseSym f) ts) = Finset.univ.biUnion fun r : Fin l ↦ recPairs (ts r) :=
  PaperLib.Computability.recPairs_base f ts

/-- Simplification of `recPairs` on a shallow recursive call `recSym j (.var i)`. -/
lemma recPairs_rec_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (i : Fin k) :
    recPairs (.func (recSym (L₀ := L₀) j) ![Term.var i]) = {(i, j)} :=
  PaperLib.Computability.recPairs_rec_var j i

/-- Combined GNF Conditions 1--3 on a term `t : (withUnaryFuns L₀ n).Term (Fin k)`. -/
abbrev IsGNFTerm := @PaperLib.Computability.IsGNFTerm

/-- Definitional unfolding of `IsGNFTerm`. -/
lemma isGNFTerm_def {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) :
    IsGNFTerm t =
      (HasShallowRecCalls t ∧
      (∀ i j₁ j₂, (i, j₁) ∈ recPairs t → (i, j₂) ∈ recPairs t → j₁ = j₂) ∧
      (∀ i j, (i, j) ∈ recPairs t → i ∉ xVars t)) :=
  PaperLib.Computability.isGNFTerm_def t

/-- Reduced base-language term `t^{\overline{y}}(\overline{x}, \overline{y})`. -/
abbrev toXYTerm := @PaperLib.Computability.toXYTerm

/-- Simplification of `toXYTerm` on a variable term. -/
lemma toXYTerm_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} (i : Fin k) :
    toXYTerm (L₀ := L₀) (n := n) (.var i) = .var (.inl i) :=
  PaperLib.Computability.toXYTerm_var i

/-- Simplification of `toXYTerm` on a base function symbol application. -/
lemma toXYTerm_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    toXYTerm (.func (baseSym f) ts) = .func f fun r ↦ toXYTerm (ts r) :=
  PaperLib.Computability.toXYTerm_base f ts

/-- Simplification of `toXYTerm` on a shallow recursive call `recSym j (.var i)`. -/
lemma toXYTerm_rec_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (i : Fin k) :
    toXYTerm (.func (recSym (L₀ := L₀) j) ![Term.var i]) = .var (.inr i) :=
  PaperLib.Computability.toXYTerm_rec_var j i

/-- Set `V_x(t^{\overline{y}})` of `x`-variable indices occurring in `toXYTerm t`. -/
noncomputable abbrev xVarIndices := @PaperLib.Computability.xVarIndices

/-- Set `V_y(t^{\overline{y}})` of `y`-variable indices occurring in `toXYTerm t`. -/
noncomputable abbrev yVarIndices := @PaperLib.Computability.yVarIndices

/-- Characterization of `xVarIndices` via `(toXYTerm t).varFinset`. -/
lemma mem_xVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (i : Fin k) :
    i ∈ xVarIndices t ↔ Sum.inl i ∈ (toXYTerm t).varFinset :=
  PaperLib.Computability.mem_xVarIndices t i

/-- Characterization of `yVarIndices` via `(toXYTerm t).varFinset`. -/
lemma mem_yVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (i : Fin k) :
    i ∈ yVarIndices t ↔ Sum.inr i ∈ (toXYTerm t).varFinset :=
  PaperLib.Computability.mem_yVarIndices t i

/-- On any term satisfying `HasShallowRecCalls t`, `xVarIndices t = xVars t`. -/
theorem xVarIndices_eq_xVars {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : HasShallowRecCalls t) :
    xVarIndices t = xVars t :=
  PaperLib.Computability.xVarIndices_eq_xVars ht

/-- On any term satisfying `HasShallowRecCalls t`, `i ∈ yVarIndices t` iff
`∃ j, (i, j) ∈ recPairs t`. -/
theorem mem_yVarIndices_iff_exists_recPairs {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : HasShallowRecCalls t) (i : Fin k) :
    i ∈ yVarIndices t ↔ ∃ j : Fin n, (i, j) ∈ recPairs t :=
  PaperLib.Computability.mem_yVarIndices_iff_exists_recPairs ht i

/-- Under `IsGNFTerm t`, `xVarIndices t` and `yVarIndices t` are disjoint (GNF Condition 3). -/
theorem disjoint_xVarIndices_yVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : IsGNFTerm t) :
    Disjoint (xVarIndices t) (yVarIndices t) :=
  PaperLib.Computability.disjoint_xVarIndices_yVarIndices ht

/-- Constructive extractor returning `some j` when `recSym j (var i)` appears in `t`. -/
abbrev recCallTarget := @PaperLib.Computability.recCallTarget

/-- On any term satisfying `HasShallowRecCalls t`, `recCallTarget t i = some j` implies
`(i, j) ∈ recPairs t`. -/
theorem mem_recPairs_of_recCallTarget {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : HasShallowRecCalls t)
    {i : Fin k} {j : Fin n} (h : recCallTarget t i = some j) :
    (i, j) ∈ recPairs t :=
  PaperLib.Computability.mem_recPairs_of_recCallTarget ht h

/-- On any `IsGNFTerm t`, `recCallTarget t i = some j ↔ (i, j) ∈ recPairs t`. -/
theorem recCallTarget_eq_some_iff {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : IsGNFTerm t) {i : Fin k} {j : Fin n} :
    recCallTarget t i = some j ↔ (i, j) ∈ recPairs t :=
  PaperLib.Computability.recCallTarget_eq_some_iff ht

/-- On any `IsGNFTerm t`, `(recCallTarget t i).isSome ↔ i ∈ yVarIndices t`. -/
theorem isSome_recCallTarget_iff {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : IsGNFTerm t) (i : Fin k) :
    (recCallTarget t i).isSome ↔ i ∈ yVarIndices t :=
  PaperLib.Computability.isSome_recCallTarget_iff ht i

/-- Realizing a GNF term `t` under `recStructure L₀ g` equals realizing the base reduced term
`toXYTerm t` with `x_i ↦ ws i` and `y_i ↦ g j (ws i)`. -/
theorem realize_toXYTerm {M : Type*} (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)]
    {n k : ℕ} (g : Fin n → HWList M → HWList M) {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (ht : IsGNFTerm t) (ws : Fin k → HWList M) (d : HWList M) :
    rawEvalTerm L₀ g t ws =
      (toXYTerm t).realize (Sum.elim ws fun i ↦
        match recCallTarget t i with
        | some j => g j (ws i)
        | none => d) :=
  PaperLib.Computability.realize_toXYTerm L₀ g ht ws d

/-- Strict evaluation of `t : (withUnaryFuns L₀ n).Term (Fin k)` under `g`. -/
noncomputable abbrev strictEvalTerm := @PaperLib.Computability.strictEvalTerm

/-- Definitional unfolding of `strictEvalTerm`. -/
lemma strictEvalTerm_def {M : Type*} (falseAtom : M) (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n k : ℕ} (g : Fin n → HWList M → HWList M)
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (ws : Fin k → HWList M) :
    strictEvalTerm falseAtom L₀ g t ws =
      @ite _ (∃ i : Fin k, ∃ j : Fin n, recCallTarget t i = some j ∧ g j (ws i) = .atom falseAtom)
        (Classical.propDecidable _)
        (.atom falseAtom)
        ((toXYTerm t).realize (Sum.elim ws fun i ↦
          match recCallTarget t i with
          | some j => g j (ws i)
          | none => .atom falseAtom)) :=
  PaperLib.Computability.strictEvalTerm_def falseAtom L₀ g t ws

/-- Agreement of `strictEvalTerm` when `g` and `h` agree at all recursive calls of `t`. -/
theorem strictEvalTerm_congr {M : Type*} (falseAtom : M) (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n k : ℕ} {g h : Fin n → HWList M → HWList M}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} {ws : Fin k → HWList M}
    (hgh : ∀ i j, recCallTarget t i = some j → g j (ws i) = h j (ws i)) :
    strictEvalTerm falseAtom L₀ g t ws = strictEvalTerm falseAtom L₀ h t ws :=
  PaperLib.Computability.strictEvalTerm_congr falseAtom L₀ hgh

/-- When `yVarIndices t = ∅` (and `IsGNFTerm t`), `strictEvalTerm` has no recursive calls. -/
theorem strictEvalTerm_of_yVarIndices_empty {M : Type*} (falseAtom : M)
    (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)] {n k : ℕ}
    (g : Fin n → HWList M → HWList M) {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (ht : IsGNFTerm t) (hy : yVarIndices t = ∅) (ws : Fin k → HWList M) :
    strictEvalTerm falseAtom L₀ g t ws =
      (toXYTerm t).realize (Sum.elim ws fun _ ↦ .atom falseAtom) :=
  PaperLib.Computability.strictEvalTerm_of_yVarIndices_empty falseAtom L₀ g ht hy ws

/-! ### Section 4: Polynomial Encodings and `GNFSystem` / `IsPolyGNFSystem` -/

/-- Unary bit-string encoding `List.replicate j.1 true` of `j : Fin n`. -/
abbrev encodeFinBits := @PaperLib.Computability.encodeFinBits

/-- Definitional unfolding of `encodeFinBits`. -/
lemma encodeFinBits_def {n : ℕ} (j : Fin n) :
    encodeFinBits j = List.replicate j.1 true :=
  PaperLib.Computability.encodeFinBits_def j

/-- Exact bit-length of `encodeFinBits j`. -/
lemma length_encodeFinBits {n : ℕ} (j : Fin n) :
    (encodeFinBits j).length = j.1 :=
  PaperLib.Computability.length_encodeFinBits j

/-- `encodeFinBits` is injective on `Fin n`. -/
theorem encodeFinBits_injective (n : ℕ) : Function.Injective (encodeFinBits (n := n)) :=
  PaperLib.Computability.encodeFinBits_injective n

/-- Bit-chunk encoding of `List (Option (Fin n))` using `encodeOptionBits encodeFinBits`. -/
abbrev encodeRecCallList := PaperLib.Computability.encodeRecCallList

/-- Definitional unfolding of `encodeRecCallList`. -/
lemma encodeRecCallList_def (n : ℕ) (calls : List (Option (Fin n))) :
    encodeRecCallList n calls = encodeBitChunks (calls.map (encodeOptionBits encodeFinBits)) :=
  PaperLib.Computability.encodeRecCallList_def n calls

/-- `encodeRecCallList n` is injective. -/
theorem encodeRecCallList_injective (n : ℕ) : Function.Injective (encodeRecCallList n) :=
  PaperLib.Computability.encodeRecCallList_injective n

/-- Bit-chunk encoding of `List (HWList M)` obtained by serializing each element via
`encodeListToBits (e w)` and wrapping with `encodeBitChunks`. -/
noncomputable abbrev encodeHWList := @PaperLib.Computability.encodeHWList

/-- Definitional unfolding of `encodeHWList`. -/
lemma encodeHWList_def {M Γ : Type} [Finite Γ] (e : HWList M → List Γ)
    (ws : List (HWList M)) :
    encodeHWList e ws = encodeBitChunks (ws.map fun w ↦ encodeListToBits (e w)) :=
  PaperLib.Computability.encodeHWList_def e ws

/-- Exact bit-length of `encodeHWList e ws`. -/
theorem length_encodeHWList {M Γ : Type} [Finite Γ] (e : HWList M → List Γ)
    (ws : List (HWList M)) :
    (encodeHWList e ws).length =
      2 * (ws.map fun w ↦ (e w).length * finiteSymbolBitWidth Γ).sum + 2 * ws.length :=
  PaperLib.Computability.length_encodeHWList e ws

/-- A GNF-system over `HWList M` with base signature `L₀`, distinguished false urelement
`falseAtom : M`, `n` initial functions `f₀ : Fin n → HWList M → HWList M`, generative term
families `T : Fin n → Set (Σ k, (withUnaryFuns L₀ n).Term (Fin k))`, selector functions
`γ : Fin n → HWList M → Option (Σ k, (withUnaryFuns L₀ n).Term (Fin k))`, and term encoding
`eTerm`. -/
structure GNFSystem {M Γ : Type} [Finite Γ] (e : HWList M → List Γ) (falseAtom : M)
    (L₀ : FirstOrder.Language.{0, 0}) [L₀.Structure (HWList M)] (n : ℕ) where
  /-- Initial functions `f₁, ..., f_n` of the GNF-system. -/
  f₀ : Fin n → HWList M → HWList M
  /-- Generative families `T₁, ..., T_n` of terms in `withUnaryFuns L₀ n`. -/
  T : Fin n → Set (Σ k, (withUnaryFuns L₀ n).Term (Fin k))
  /-- Selector functions `γ₁, ..., γ_n : HW(M) → T_i ∪ {false}` (where `none` models `false`). -/
  γ : Fin n → HWList M → Option (Σ k, (withUnaryFuns L₀ n).Term (Fin k))
  /-- Bit-string encoding of terms in `Σ k, (withUnaryFuns L₀ n).Term (Fin k)`. -/
  eTerm : (Σ k, (withUnaryFuns L₀ n).Term (Fin k)) → List Bool
  /-- Every non-`false` output `γ i w = some kt` belongs to the family `T i`. -/
  γ_mem : ∀ i w kt, γ i w = some kt → kt ∈ T i

/-- Polynomial-time GNF-system conditions (`main.tex` lines 88--95) on top of
`IsPolyHWListEncoding e falseAtom`:
1. Hereditary list encoding satisfies standard constructor overhead `1 + ∑ |u| ≤ |list ws|` and
   non-expanding tail `|w.tail| ≤ |w|` (so `rank` and `subnodeCount` are linearly bounded).
2. Initial functions `f₀ i` and selectors `γ i` are computable in polynomial time.
3. Every term in `T i` satisfies GNF syntactic Conditions 1--3 (`IsGNFTerm`).
4. Term arity, recursive-call pattern `recCallTarget`, and `toXYTerm` realization are uniformly
   computable in polynomial time under `eTerm` and `encodeHWList e`.
5. Every term in `T i` with non-empty `yVarIndices` satisfies the non-expansive size bound
   `|t^{\overline{y}}(\overline{w}, \overline{l})| ≤ |\overline{w}| + |\overline{l}|`. -/
class IsPolyGNFSystem {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) : Prop extends IsPolyHWListEncoding e falseAtom where
  /-- Constructor overhead bound `1 + ∑ |e u| ≤ |e (.list ws)|`. -/
  one_add_sum_children_length_le : ∀ ws : List (HWList M),
    1 + (ws.map fun u ↦ (e u).length).sum ≤ (e (.list ws)).length
  /-- Non-expanding tail length `|e w.tail| ≤ |e w|`. -/
  tail_length_le : ∀ w : HWList M, (e w.tail).length ≤ (e w).length
  /-- Each initial function `S.f₀ i` is computable in polynomial time. -/
  computable_f₀ : ∀ i : Fin n, ComputableInPolyTime e e (S.f₀ i)
  /-- Each selector `S.γ i` is computable in polynomial time under `encodeOptionBits S.eTerm`. -/
  computable_γ : ∀ i : Fin n, ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i)
  /-- GNF Conditions 1--3 hold for every term in every generative family `S.T i`. -/
  gnf_terms : ∀ i : Fin n, ∀ kt ∈ S.T i, IsGNFTerm kt.2
  /-- Extracting the term arity `kt.1` in unary from `S.eTerm kt` is computable in poly time. -/
  computable_termArity : ComputableInPolyTime S.eTerm unaryUnit (fun kt ↦ kt.1)
  /-- Extracting the recursive-call list `List.ofFn (recCallTarget kt.2)` is computable in poly
  time. -/
  computable_recCalls : ComputableInPolyTime S.eTerm (encodeRecCallList n)
    (fun kt ↦ List.ofFn (recCallTarget kt.2))
  /-- Evaluating `(toXYTerm kt.2).realize` on `(wx, vy)` is uniformly computable in poly time. -/
  computable_evalTerm : ComputableInPolyTime
    (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
    (fun p ↦ (toXYTerm p.1.2).realize
      (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
        (fun r ↦ p.2.2.getD r.1 (.atom falseAtom))))
  /-- GNF Condition 5: whenever `yVarIndices kt.2` is non-empty, `|(toXYTerm kt.2).realize v|`
  is bounded by the sum of the encoding lengths of the occurring `x`- and `y`-arguments. -/
  size_bound_of_nonempty_y : ∀ i : Fin n, ∀ kt ∈ S.T i, (yVarIndices kt.2).Nonempty →
    ∀ v : Fin kt.1 ⊕ Fin kt.1 → HWList M,
      (e ((toXYTerm kt.2).realize v)).length ≤
        (∑ r ∈ xVarIndices kt.2, (e (v (.inl r))).length) +
        (∑ r ∈ yVarIndices kt.2, (e (v (.inr r))).length)

/-- Structural `subnodeCount` is bounded by encoding length `(e w).length`. -/
theorem subnodeCount_le_length_of_polyGNF {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] (w : HWList M) :
    w.subnodeCount ≤ (e w).length :=
  PaperLib.Computability.subnodeCount_le_length_of_polyHW e falseAtom
    hS.one_add_sum_children_length_le w

/-- Structural `rank` is bounded by encoding length `(e w).length`. -/
theorem rank_le_length_of_polyGNF {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] (w : HWList M) :
    w.rank ≤ (e w).length :=
  PaperLib.Computability.rank_le_length_of_polyHW e
    hS.one_add_sum_children_length_le w

/-- List arity `w.arity` is bounded by encoding length `(e w).length`. -/
theorem arity_le_length_of_polyHW {M Γ : Type} [Finite Γ] (e : HWList M → List Γ)
    (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom] (w : HWList M) :
    w.arity ≤ (e w).length :=
  PaperLib.Computability.arity_le_length_of_polyHW e falseAtom w

end Papers.arxiv_2407_02515
