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

public import Papers.arxiv_2407_02515.Defs
public import Papers.arxiv_2407_02515.FixedPoint
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Papers.arxiv_2407_02515.BitDecoding
import Mathlib.Tactic.FinCases

/-!
# Errata Counterexample for Non-Strict Term Evaluation in `Γ`

Formalizes the counterexample demonstrating why the un-repaired operator `rawGammaStep`
(evaluating terms via non-strict `rawEvalTerm` literally matching
`main.tex` lines 50--78 without strictness on the distinguished
`false` atom) fails both monotonicity and iterative chain extension on a genuine polynomial-time
GNF-system `errataSystem`, and contrasts this with the repaired strict operator `gammaStep` and
its least fixed point `fStar`.

## Main declarations

- **Un-repaired operator and iterates**: `rawGammaStep`, `rawGammaStep_def`, branch evaluation
  lemmas (`rawGammaStep_of_f₀_ne`, `rawGammaStep_of_f₀_eq`, `rawGammaStep_of_γ_none`,
  `rawGammaStep_of_γ_some`, `rawGammaStep_of_arity_ne`), `rawIterFn`, `rawIterFn_zero`,
  `rawIterFn_succ`.
- **Concrete `IsPolyGNFSystem` witness**: `errataLang`, `instErrataLangStructure`,
  `errataConstTerm`, `errataCheckRecTerm`, `errataTermSpec`, `errataSystem`, and
  `instIsPolyGNFSystemErrataSystem`.
- **Counterexample and contrast theorems**: `errataSystem_rawGammaStep_not_monotone`,
  `errataSystem_rawIterFn_not_extends`, and `errataSystem_strict_fixedPoint_eval`.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` lines 50--78 (`eq:fiteration` and monotonicity/chain
  extension claims for `Γ`).
-/

public section

namespace Papers.arxiv_2407_02515

open Computability FirstOrder FirstOrder.Language Turing

/-! ### Section 1: Un-Repaired Operator `rawGammaStep` and Iterates `rawIterFn` -/

/-- Un-repaired one-step operator `Γ` matching `main.tex` lines 50--58 literally: when
`S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity = k`, it evaluates `t` via
non-strict `rawEvalTerm` rather than `strictEvalTerm`. -/
noncomputable def rawGammaStep {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    (i : Fin n) (w : HWList M) : HWList M :=
  @ite _ (S.f₀ i w ≠ .atom falseAtom) (Classical.propDecidable _) (S.f₀ i w)
    (match S.γ i w with
    | none => .atom falseAtom
    | some ⟨k, t⟩ =>
      if w.arity = k then
        rawEvalTerm L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom))
      else .atom falseAtom)

/-- Definitional unfolding of `rawGammaStep`. -/
lemma rawGammaStep_def {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    (i : Fin n) (w : HWList M) :
    rawGammaStep S g i w =
      @ite _ (S.f₀ i w ≠ .atom falseAtom) (Classical.propDecidable _) (S.f₀ i w)
        (match S.γ i w with
        | none => .atom falseAtom
        | some ⟨k, t⟩ =>
          if w.arity = k then
            rawEvalTerm L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom))
          else .atom falseAtom) := by
  rfl

/-- When `S.f₀ i w ≠ .atom falseAtom`, `rawGammaStep S g i w` preserves `S.f₀ i w`. -/
theorem rawGammaStep_of_f₀_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w ≠ .atom falseAtom) :
    rawGammaStep S g i w = S.f₀ i w := by
  rw [rawGammaStep_def]
  simp only [ne_eq, hf, not_false_eq_true, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom`, `rawGammaStep S g i w` dispatches on `S.γ i w`. -/
theorem rawGammaStep_of_f₀_eq {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w = .atom falseAtom) :
    rawGammaStep S g i w =
      match S.γ i w with
      | none => .atom falseAtom
      | some ⟨k, t⟩ =>
        if w.arity = k then
          rawEvalTerm L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom))
        else .atom falseAtom := by
  have hnot : ¬ (S.f₀ i w ≠ .atom falseAtom) := fun h ↦ h hf
  rw [rawGammaStep_def]
  simp only [hnot, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom` and `S.γ i w = none`, `rawGammaStep S g i w` returns
`.atom falseAtom`. -/
theorem rawGammaStep_of_γ_none {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = none) :
    rawGammaStep S g i w = .atom falseAtom := by
  rw [rawGammaStep_of_f₀_eq S g hf, hγ]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity = k`,
`rawGammaStep S g i w` evaluates `t` non-strictly via `rawEvalTerm` on the children of `w`. -/
theorem rawGammaStep_of_γ_some {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} {k : ℕ} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity = k) :
    rawGammaStep S g i w =
      rawEvalTerm L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom)) := by
  rw [rawGammaStep_of_f₀_eq S g hf, hγ]
  simp only [har, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity ≠ k`,
`rawGammaStep S g i w` returns `.atom falseAtom`. -/
theorem rawGammaStep_of_arity_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} {k : ℕ} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity ≠ k) :
    rawGammaStep S g i w = .atom falseAtom := by
  rw [rawGammaStep_of_f₀_eq S g hf, hγ]
  simp only [har, ↓reduceIte]

/-- The `k`-th finite iteration `f^{(k)}` of the un-repaired operator `rawGammaStep S` starting
from `S.f₀`. -/
noncomputable def rawIterFn {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) : ℕ → Fin n → HWList M → HWList M
  | 0 => S.f₀
  | k + 1 => rawGammaStep S (rawIterFn S k)

/-- Definitional unfolding of `rawIterFn`. -/
lemma rawIterFn_def {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (k : ℕ) :
    rawIterFn S k = match k with | 0 => S.f₀ | k' + 1 => rawGammaStep S (rawIterFn S k') := by
  cases k <;> rfl

/-- The `0`-th un-repaired iterate `rawIterFn S 0` is `S.f₀`. -/
@[simp] theorem rawIterFn_zero {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) :
    rawIterFn S 0 = S.f₀ := by
  rfl

/-- The `(k + 1)`-th un-repaired iterate `rawIterFn S (k + 1)` is
`rawGammaStep S (rawIterFn S k)`. -/
@[simp] theorem rawIterFn_succ {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (k : ℕ) :
    rawIterFn S (k + 1) = rawGammaStep S (rawIterFn S k) := by
  rfl

/-! ### Section 2: Concrete Genuine `IsPolyGNFSystem` Witness `errataSystem` -/

/-- Base first-order language for the counterexample system: one `0`-ary symbol (`Unit`) and
one `1`-ary check symbol (`Unit`), with no higher-arity functions or relations. -/
abbrev errataLang : FirstOrder.Language.{0, 0} where
  Functions := fun
    | 0 => Unit
    | 1 => Unit
    | _ => Empty
  Relations := fun _ ↦ Empty

/-- Canonical `errataLang`-structure on `HWList ℕ`: the `0`-ary symbol evaluates to `.list []`,
and the `1`-ary check symbol returns `.list []` when its argument equals `.atom 0` and `.atom 0`
otherwise. -/
instance instErrataLangStructure : errataLang.Structure (HWList ℕ) where
  funMap {l} f xs :=
    match l, f with
    | 0, () => .list []
    | 1, () => if xs 0 = .atom 0 then .list [] else .atom 0
    | _ + 2, e => Empty.elim e
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the `0`-ary symbol of `errataLang` under `instErrataLangStructure`. -/
@[simp] lemma errataLang_funMap_zero (f : errataLang.Functions 0) (xs : Fin 0 → HWList ℕ) :
    @Structure.funMap errataLang (HWList ℕ) instErrataLangStructure 0 f xs = .list [] := by
  cases f; rfl

/-- Evaluation of the `1`-ary symbol of `errataLang` under `instErrataLangStructure`. -/
@[simp] lemma errataLang_funMap_one (f : errataLang.Functions 1) (xs : Fin 1 → HWList ℕ) :
    @Structure.funMap errataLang (HWList ℕ) instErrataLangStructure 1 f xs =
      if xs 0 = .atom 0 then .list [] else .atom 0 := by
  cases f; rfl

/-- Constant `0`-ary term evaluating to `.list []`. -/
def errataConstTerm : (withUnaryFuns errataLang 1).Term (Fin 0) :=
  .func (baseSym (L₀ := errataLang) (n := 1) ()) Fin.elim0

/-- Definitional unfolding of `errataConstTerm`. -/
lemma errataConstTerm_def :
    errataConstTerm = .func (baseSym (L₀ := errataLang) (n := 1) ()) Fin.elim0 := by
  rfl

/-- Unary GNF term applying the `1`-ary check symbol to the shallow recursive call
`recSym 0 (.var 0)`. -/
def errataCheckRecTerm : (withUnaryFuns errataLang 1).Term (Fin 1) :=
  .func (baseSym (L₀ := errataLang) (n := 1) ()) ![.func (recSym 0) ![.var 0] ]

/-- Definitional unfolding of `errataCheckRecTerm`. -/
lemma errataCheckRecTerm_def :
    errataCheckRecTerm =
      .func (baseSym (L₀ := errataLang) (n := 1) ()) ![.func (recSym 0) ![.var 0] ] := by
  rfl

/-- Semantic normal-form classifier `(mode, isY, idx) : Fin 5 × Bool × ℕ` for any term
`s : errataLang.Term (Fin k ⊕ Fin k)`:
- `mode = 0`: constant `.list []`;
- `mode = 1`: constant `.atom 0`;
- `mode = 2`: variable `wx.getD idx (.atom 0)` (`isY = false`) or `vy.getD idx (.atom 0)`
  (`isY = true`);
- `mode = 3`: `check (var)`;
- `mode = 4`: `check (check (var))`. -/
def errataTermSpec {k : ℕ} : errataLang.Term (Fin k ⊕ Fin k) → Fin 5 × Bool × ℕ
  | .var (.inl i) => (2, false, i.1)
  | .var (.inr i) => (2, true, i.1)
  | @Term.func _ _ 0 _ _ => (0, false, 0)
  | @Term.func _ _ 1 _ ts =>
    let spec := errataTermSpec (ts 0)
    match spec.1 with
    | 0 => (1, false, 0)
    | 1 => (0, false, 0)
    | 2 => (3, spec.2.1, spec.2.2)
    | 3 => (4, spec.2.1, spec.2.2)
    | 4 => (3, spec.2.1, spec.2.2)
  | @Term.func _ _ (_ + 2) e _ => Empty.elim e

private def errataEvalSpec (spec : Fin 5 × Bool × ℕ) (wx vy : List (HWList ℕ)) : HWList ℕ :=
  let arg := if spec.2.1 then vy.getD spec.2.2 (.atom 0) else wx.getD spec.2.2 (.atom 0)
  match spec.1 with
  | 0 => .list []
  | 1 => .atom 0
  | 2 => arg
  | 3 => if arg = .atom 0 then .list [] else .atom 0
  | 4 => if arg = .atom 0 then .atom 0 else .list []

private lemma realize_eq_errataEvalSpec {k : ℕ} (s : errataLang.Term (Fin k ⊕ Fin k))
    (wx vy : List (HWList ℕ)) :
    s.realize (Sum.elim (fun r : Fin k ↦ wx.getD r.1 (.atom 0))
      (fun r : Fin k ↦ vy.getD r.1 (.atom 0))) =
      errataEvalSpec (errataTermSpec s) wx vy := by
  induction s with
  | var v => cases v <;> rfl
  | @func l f ts ih =>
    cases l with
    | zero =>
      cases f
      simp [Term.realize_func, errataTermSpec, errataEvalSpec]
    | succ l =>
      cases l with
      | zero =>
        cases f
        simp only [Term.realize_func, errataLang_funMap_one, ih 0]
        change (if errataEvalSpec (errataTermSpec (ts 0)) wx vy = .atom 0
            then HWList.list [] else HWList.atom 0) =
          errataEvalSpec (errataTermSpec (@Term.func errataLang _ 1 () ts)) wx vy
        rcases hspec : errataTermSpec (ts 0) with ⟨m, isY, idx⟩
        fin_cases m <;> dsimp only [errataTermSpec] <;> rw [hspec] <;>
          simp only [errataEvalSpec]
        · simp
        · simp
        · split_ifs <;> simp_all
        · split_ifs <;> simp_all
      | succ _ => exact Empty.elim f

private def errataTermChunks (kt : Σ k, (withUnaryFuns errataLang 1).Term (Fin k)) :
    List (List Bool) :=
  let spec := errataTermSpec (toXYTerm kt.2)
  [ List.replicate kt.1 true,
    encodeRecCallList 1 (List.ofFn (recCallTarget kt.2)),
    [spec.2.1],
    List.replicate spec.2.2 true,
    List.replicate spec.1.1 true ]

/-- Concrete `1`-function GNF-system over `HWList ℕ` with `falseAtom = 0`, `f₀ _ _ = .atom 0`,
`T 0 = { ⟨0, errataConstTerm⟩, ⟨1, errataCheckRecTerm⟩ }`, and `γ 0` selecting
`errataConstTerm` at `.atom 0` and `errataCheckRecTerm` at `.list [.atom 0]`. -/
def errataSystem : GNFSystem (encodeHWBits encodeBinaryNat) 0 errataLang 1 where
  f₀ _ _ := .atom 0
  T _ := { ⟨0, errataConstTerm⟩, ⟨1, errataCheckRecTerm⟩ }
  γ _ w :=
    if w = .atom 0 then some ⟨0, errataConstTerm⟩
    else if w = .list [.atom 0] then some ⟨1, errataCheckRecTerm⟩
    else none
  eTerm kt := encodeBitChunks (errataTermChunks kt)
  γ_mem i w kt h := by
    fin_cases i
    split_ifs at h with h0 h1
    · obtain rfl := Option.some.inj h; left; rfl
    · obtain rfl := Option.some.inj h; right; rfl

/-- Definitional unfolding of `errataSystem.f₀`. -/
@[simp] lemma errataSystem_f₀ (i : Fin 1) (w : HWList ℕ) :
    errataSystem.f₀ i w = .atom 0 := by
  rfl

/-- Definitional unfolding of `errataSystem.γ`. -/
lemma errataSystem_γ_apply (i : Fin 1) (w : HWList ℕ) :
    errataSystem.γ i w =
      if w = .atom 0 then some ⟨0, errataConstTerm⟩
      else if w = .list [.atom 0] then some ⟨1, errataCheckRecTerm⟩
      else none := by
  rfl

/-- Definitional unfolding of `errataSystem.T`. -/
lemma errataSystem_T_apply (i : Fin 1) :
    errataSystem.T i = { ⟨0, errataConstTerm⟩, ⟨1, errataCheckRecTerm⟩ } := by
  rfl

section PolyProofHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma reencodeTarget {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ} (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma errata_computable_chunks :
    ComputableInPolyTime errataSystem.eTerm encodeBitChunks errataTermChunks :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma errata_computable_chunk (idx : ℕ) :
    ComputableInPolyTime errataSystem.eTerm (id : List Bool → List Bool)
      (fun kt ↦ (errataTermChunks kt).getD idx []) :=
  (errata_computable_chunks.prodMk (pconst idx)).comp computableInPolyTime_bitChunks_getD

private lemma errata_computable_evalTerm :
    let e := encodeHWBits encodeBinaryNat
    ComputableInPolyTime
      (encodeProdList errataSystem.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom 0))
          (fun r ↦ p.2.2.getD r.1 (.atom 0)))) := by
  intro e
  let P := (Σ k, (withUnaryFuns errataLang 1).Term (Fin k)) × (List (HWList ℕ) × List (HWList ℕ))
  let enc := encodeProdList errataSystem.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))
  have he_inj : Function.Injective e := encodeHWBits_injective encodeBinaryNat_injective
  have hisY : ComputableInPolyTime enc encodeBool
      (fun p : P ↦ (errataTermSpec (toXYTerm p.1.2)).2.1) :=
    ((pfst.comp (errata_computable_chunk 2)).comp computableInPolyTime_list_headD).of_eq fun p ↦
      rfl
  have hidx : ComputableInPolyTime enc unaryUnit
      (fun p : P ↦ (errataTermSpec (toXYTerm p.1.2)).2.2) :=
    ((pfst.comp (errata_computable_chunk 3)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun p ↦ by
        simp [errataTermChunks]
  have hmode : ComputableInPolyTime enc unaryUnit
      (fun p : P ↦ (errataTermSpec (toXYTerm p.1.2)).1.1) :=
    ((pfst.comp (errata_computable_chunk 4)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun p ↦ by
        simp [errataTermChunks]
  have hgetX : ComputableInPolyTime enc e
      (fun p : P ↦ p.2.1.getD (errataTermSpec (toXYTerm p.1.2)).2.2 (.atom 0)) :=
    ((psnd.comp pfst).prodMk hidx).comp (computableInPolyTime_encodeHWList_getD e 0)
  have hgetY : ComputableInPolyTime enc e
      (fun p : P ↦ p.2.2.getD (errataTermSpec (toXYTerm p.1.2)).2.2 (.atom 0)) :=
    ((psnd.comp psnd).prodMk hidx).comp (computableInPolyTime_encodeHWList_getD e 0)
  have harg : ComputableInPolyTime enc e
      (fun p : P ↦
        let spec := errataTermSpec (toXYTerm p.1.2)
        if spec.2.1 then p.2.2.getD spec.2.2 (.atom 0) else p.2.1.getD spec.2.2 (.atom 0)) :=
    ComputableInPolyTime.ite hisY hgetY hgetX
  have hargZero : ComputableInPolyTime enc encodeBool
      (fun p : P ↦
        let spec := errataTermSpec (toXYTerm p.1.2)
        decide ((if spec.2.1 then p.2.2.getD spec.2.2 (.atom 0)
          else p.2.1.getD spec.2.2 (.atom 0)) = .atom 0)) :=
    (harg.prodMk (pconst (eb := e) (.atom 0))).comp (computableInPolyTime_eq_of_injective he_inj)
  have hmEq : ∀ c : ℕ, ComputableInPolyTime enc encodeBool
      (fun p : P ↦ decide ((errataTermSpec (toXYTerm p.1.2)).1.1 = c)) := fun c ↦
    (hmode.prodMk (pconst c)).comp computableInPolyTime_eq_unary
  have hbranch3 : ComputableInPolyTime enc e
      (fun p : P ↦
        let spec := errataTermSpec (toXYTerm p.1.2)
        if decide ((if spec.2.1 then p.2.2.getD spec.2.2 (.atom 0)
            else p.2.1.getD spec.2.2 (.atom 0)) = .atom 0)
        then HWList.list [] else HWList.atom 0) :=
    ComputableInPolyTime.ite hargZero (pconst (eb := e) (.list [])) (pconst (eb := e) (.atom 0))
  have hbranch4 : ComputableInPolyTime enc e
      (fun p : P ↦
        let spec := errataTermSpec (toXYTerm p.1.2)
        if decide ((if spec.2.1 then p.2.2.getD spec.2.2 (.atom 0)
            else p.2.1.getD spec.2.2 (.atom 0)) = .atom 0)
        then HWList.atom 0 else HWList.list []) :=
    ComputableInPolyTime.ite hargZero (pconst (eb := e) (.atom 0)) (pconst (eb := e) (.list []))
  have hevalSpec : ComputableInPolyTime enc e
      (fun p : P ↦ errataEvalSpec (errataTermSpec (toXYTerm p.1.2)) p.2.1 p.2.2) :=
    (ComputableInPolyTime.ite (hmEq 0) (pconst (eb := e) (.list []))
      (ComputableInPolyTime.ite (hmEq 1) (pconst (eb := e) (.atom 0))
        (ComputableInPolyTime.ite (hmEq 2) harg
          (ComputableInPolyTime.ite (hmEq 3) hbranch3 hbranch4)))).of_eq fun p ↦ by
      dsimp only
      rcases hspec : errataTermSpec (toXYTerm p.1.2) with ⟨m, isY, idx⟩
      fin_cases m <;> simp only [errataEvalSpec]
      · simp
      · simp
      · simp
      · simp only [decide_eq_true_eq]; rfl
      · simp only [decide_eq_true_eq]; rfl
  exact hevalSpec.of_eq fun ⟨kt, wx, vy⟩ ↦
    (realize_eq_errataEvalSpec (toXYTerm kt.2) wx vy).symm

end PolyProofHelpers

/-- `errataSystem` satisfies every condition of `IsPolyGNFSystem` (polynomial-time encoding,
initial functions, selectors, GNF syntactic conditions, uniform term evaluation, and non-expansive
size bound). -/
instance instIsPolyGNFSystemErrataSystem : IsPolyGNFSystem errataSystem where
  toIsPolyHWListEncoding :=
    isPolyHWListEncoding_encodeHWBits encodeBinaryNat encodeBinaryNat_injective 0
  one_add_sum_children_length_le ws := by
    rw [length_encodeHWBits_list]
    omega
  tail_length_le w := by
    cases w with
    | atom a =>
      rw [HWList.tail_atom, length_encodeHWBits_list]
      exact four_le_length_encodeHWBits encodeBinaryNat (.atom a)
    | list ws =>
      cases ws with
      | nil => simp
      | cons x xs =>
        rw [HWList.tail_list_cons, length_encodeHWBits_list, length_encodeHWBits_list]
        simp only [List.map_cons, List.sum_cons]
        omega
  computable_f₀ _ := pconst (HWList.atom 0)
  computable_γ _ := by
    let e := encodeHWBits encodeBinaryNat
    have he_inj : Function.Injective e := encodeHWBits_injective encodeBinaryNat_injective
    have heq0 : ComputableInPolyTime e encodeBool (fun w : HWList ℕ ↦ decide (w = .atom 0)) :=
      ((computableInPolyTime_id e).prodMk (pconst (eb := e) (.atom 0))).comp
        (computableInPolyTime_eq_of_injective he_inj)
    have heq1 : ComputableInPolyTime e encodeBool
        (fun w : HWList ℕ ↦ decide (w = .list [.atom 0])) :=
      ((computableInPolyTime_id e).prodMk (pconst (eb := e) (.list [.atom 0]))).comp
        (computableInPolyTime_eq_of_injective he_inj)
    exact (ComputableInPolyTime.ite heq0 (pconst (some ⟨0, errataConstTerm⟩))
      (ComputableInPolyTime.ite heq1 (pconst (some ⟨1, errataCheckRecTerm⟩))
        (pconst none))).of_eq fun w ↦ by
      simp only [errataSystem_γ_apply, decide_eq_true_eq]
  gnf_terms i kt hkt := by
    fin_cases i
    rcases hkt with rfl | rfl
    · dsimp only; rw [isGNFTerm_def]
      refine ⟨?_, ?_, ?_⟩
      · simp only [errataConstTerm, hasShallowRecCalls_base]
        intro r
        exact Fin.elim0 r
      · simp [errataConstTerm]
      · simp [errataConstTerm]
    · dsimp only; rw [isGNFTerm_def]
      refine ⟨?_, fun r j₁ j₂ _ _ ↦ Subsingleton.elim j₁ j₂, fun r j hr ↦ ?_⟩
      · simp only [errataCheckRecTerm, hasShallowRecCalls_base]
        intro r
        fin_cases r
        simp
      · simp [errataCheckRecTerm]
  computable_termArity :=
    ((errata_computable_chunk 0).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun kt ↦ by
        simp [errataTermChunks]
  computable_recCalls :=
    reencodeTarget (errata_computable_chunk 1) fun kt ↦ rfl
  computable_evalTerm := errata_computable_evalTerm
  size_bound_of_nonempty_y i kt hkt hy v := by
    fin_cases i
    rcases hkt with rfl | rfl
    · exfalso
      have hemp : yVarIndices errataConstTerm = ∅ := by
        ext r
        exact Fin.elim0 r
      dsimp only at hy
      simp only [hemp] at hy
      exact Finset.not_nonempty_empty hy
    · dsimp only
      have hhy : yVarIndices errataCheckRecTerm = {0} := by
        ext r
        fin_cases r
        simp [errataCheckRecTerm, Term.varFinset]
      have hval : (toXYTerm errataCheckRecTerm).realize v =
          if v (.inr 0) = .atom 0 then .list [] else .atom 0 := by
        simp [errataCheckRecTerm, Term.realize_func]
      have hlen_lhs :
          (encodeHWBits encodeBinaryNat ((toXYTerm errataCheckRecTerm).realize v)).length = 4 := by
        rw [hval]
        split_ifs
        · simp
        · simp [encodeHWBits_atom, length_encodeAtomBits, encodeBinaryNat_zero]
      simp only [hlen_lhs, hhy, Finset.sum_singleton]
      exact Nat.le_add_left_of_le (four_le_length_encodeHWBits encodeBinaryNat (v (.inr 0)))

/-! ### Section 3: Counterexample and Contrast Theorems -/

private lemma errataSystem_rawIterFn_one_atom :
    rawIterFn errataSystem 1 0 (.atom 0) = .list [] := by
  rw [rawIterFn_succ, rawIterFn_zero]
  have hf : errataSystem.f₀ 0 (.atom 0) = .atom 0 := rfl
  have hγ : errataSystem.γ 0 (.atom 0) = some ⟨0, errataConstTerm⟩ := by
    simp [errataSystem_γ_apply]
  rw [rawGammaStep_of_γ_some errataSystem errataSystem.f₀ hf hγ (by simp), rawEvalTerm_def]
  simp [errataConstTerm, Term.realize_func, recStructure_funMap_base]

private lemma errataSystem_rawIterFn_one_list :
    rawIterFn errataSystem 1 0 (.list [.atom 0]) = .list [] := by
  rw [rawIterFn_succ, rawIterFn_zero]
  have hf : errataSystem.f₀ 0 (.list [.atom 0]) = .atom 0 := rfl
  have hγ : errataSystem.γ 0 (.list [.atom 0]) = some ⟨1, errataCheckRecTerm⟩ := by
    simp [errataSystem_γ_apply]
  rw [rawGammaStep_of_γ_some errataSystem errataSystem.f₀ hf hγ (by simp), rawEvalTerm_def]
  simp [errataCheckRecTerm, Term.realize_func, recStructure_funMap_base, recStructure_funMap_rec]

private lemma errataSystem_rawIterFn_two_list :
    rawIterFn errataSystem 2 0 (.list [.atom 0]) = .atom 0 := by
  rw [rawIterFn_succ]
  have hf : errataSystem.f₀ 0 (.list [.atom 0]) = .atom 0 := rfl
  have hγ : errataSystem.γ 0 (.list [.atom 0]) = some ⟨1, errataCheckRecTerm⟩ := by
    simp [errataSystem_γ_apply]
  rw [rawGammaStep_of_γ_some errataSystem (rawIterFn errataSystem 1) hf hγ (by simp),
    rawEvalTerm_def]
  simp [errataCheckRecTerm, Term.realize_func, recStructure_funMap_base, recStructure_funMap_rec,
    errataSystem_rawIterFn_one_atom]

/-- Refutation of monotonicity of `rawGammaStep` (`main.tex` lines 63--74): there exist function
tuples `g ⊆ h` (namely `rawIterFn errataSystem 0` and `rawIterFn errataSystem 1`) for which
`rawGammaStep errataSystem g` is not extended by `rawGammaStep errataSystem h`. -/
theorem errataSystem_rawGammaStep_not_monotone :
    ∃ g h : Fin 1 → HWList ℕ → HWList ℕ,
      tupleExtends 0 g h ∧
      ¬ tupleExtends 0 (rawGammaStep errataSystem g) (rawGammaStep errataSystem h) := by
  refine ⟨rawIterFn errataSystem 0, rawIterFn errataSystem 1, ?_, ?_⟩
  · simp only [tupleExtends_iff, partialExtends_iff]
    intro i w hne
    exfalso
    exact hne rfl
  · intro hext
    have h1 : rawGammaStep errataSystem (rawIterFn errataSystem 0) 0 (.list [.atom 0]) =
        .list [] := by
      simpa [rawIterFn_succ] using errataSystem_rawIterFn_one_list
    have h2 : rawGammaStep errataSystem (rawIterFn errataSystem 1) 0 (.list [.atom 0]) =
        .atom 0 := by
      simpa [rawIterFn_succ] using errataSystem_rawIterFn_two_list
    have hne : rawGammaStep errataSystem (rawIterFn errataSystem 0) 0 (.list [.atom 0]) ≠
        .atom 0 := by
      rw [h1]
      intro hc
      cases hc
    have heq := tupleExtends_apply hext 0 hne
    rw [h1, h2] at heq
    cases heq

/-- Refutation of the iterative chain property (`main.tex` lines 47--71) under un-repaired
evaluation: `rawIterFn errataSystem 1` is not extended by `rawIterFn errataSystem 2`. -/
theorem errataSystem_rawIterFn_not_extends :
    ¬ tupleExtends 0 (rawIterFn errataSystem 1) (rawIterFn errataSystem 2) := by
  intro hext
  have hne : rawIterFn errataSystem 1 0 (.list [.atom 0]) ≠ .atom 0 := by
    rw [errataSystem_rawIterFn_one_list]
    intro hc
    cases hc
  have heq := tupleExtends_apply hext 0 hne
  rw [errataSystem_rawIterFn_one_list, errataSystem_rawIterFn_two_list] at heq
  cases heq

/-- Contrast with the repaired strict semantics: `iterFn errataSystem 1` keeps
`(.list [.atom 0])` at `.atom 0`, `fStar errataSystem 0 (.atom 0) = .list []`, and
`tupleExtends 0 (iterFn errataSystem 1) (iterFn errataSystem 2)` holds. -/
theorem errataSystem_strict_fixedPoint_eval :
    iterFn errataSystem 1 0 (.list [.atom 0]) = .atom 0 ∧
    fStar errataSystem 0 (.atom 0) = .list [] ∧
    tupleExtends 0 (iterFn errataSystem 1) (iterFn errataSystem 2) := by
  have h1_atom : iterFn errataSystem 1 0 (.atom 0) = .list [] := by
    rw [iterFn_succ, iterFn_zero]
    have hf : errataSystem.f₀ 0 (.atom 0) = .atom 0 := rfl
    have hγ : errataSystem.γ 0 (.atom 0) = some ⟨0, errataConstTerm⟩ := by
      simp [errataSystem_γ_apply]
    rw [gammaStep_of_γ_some errataSystem errataSystem.f₀ hf hγ (by simp)]
    have hgnf : IsGNFTerm errataConstTerm :=
      instIsPolyGNFSystemErrataSystem.gnf_terms 0 ⟨0, errataConstTerm⟩
        (by simp [errataSystem_T_apply])
    have hy : yVarIndices errataConstTerm = ∅ := by
      ext r
      exact Fin.elim0 r
    rw [strictEvalTerm_of_yVarIndices_empty 0 errataLang errataSystem.f₀ hgnf hy]
    simp [errataConstTerm, Term.realize_func]
  have h1_list : iterFn errataSystem 1 0 (.list [.atom 0]) = .atom 0 := by
    rw [iterFn_succ, iterFn_zero]
    have hf : errataSystem.f₀ 0 (.list [.atom 0]) = .atom 0 := rfl
    have hγ : errataSystem.γ 0 (.list [.atom 0]) = some ⟨1, errataCheckRecTerm⟩ := by
      simp [errataSystem_γ_apply]
    rw [gammaStep_of_γ_some errataSystem errataSystem.f₀ hf hγ (by simp), strictEvalTerm_def]
    have hgnf : IsGNFTerm errataCheckRecTerm :=
      instIsPolyGNFSystemErrataSystem.gnf_terms 0 ⟨1, errataCheckRecTerm⟩
        (by simp [errataSystem_T_apply])
    have hrc : recCallTarget errataCheckRecTerm 0 = some 0 :=
      (recCallTarget_eq_some_iff hgnf).mpr (by
        rw [errataCheckRecTerm_def, recPairs_base]
        exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp⟩)
    have hex : ∃ i : Fin 1, ∃ j : Fin 1,
        recCallTarget errataCheckRecTerm i = some j ∧
        errataSystem.f₀ j ((HWList.list [.atom 0]).children.getD i.1 (.atom 0)) = .atom 0 :=
      ⟨0, 0, hrc, rfl⟩
    simp only [hex, ↓reduceIte]
  have hfstar_atom : fStar errataSystem 0 (.atom 0) = .list [] := by
    have hne : iterFn errataSystem 1 0 (.atom 0) ≠ .atom 0 := by
      rw [h1_atom]
      intro hc
      cases hc
    rw [fStar_eq_iterFn_of_ne errataSystem hne, h1_atom]
  exact ⟨h1_list, hfstar_atom, iterFn_step_extends errataSystem 1⟩

end Papers.arxiv_2407_02515
