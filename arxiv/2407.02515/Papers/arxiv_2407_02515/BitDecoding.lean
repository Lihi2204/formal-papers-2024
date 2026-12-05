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
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.HereditaryList
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Tactic.FinCases

/-!
# Fixed-Width Bit Decoding and Polynomial-Time Re-Encoding Helpers

Polynomial-time bit decoding and list re-encoding primitives supporting *Functional variant of
Polynomial Analogue of Gandy's Fixed Point Theorem* (`arXiv:2407.02515v1`):

- Fixed-width symbol and list decoders `decodeSymbolBits` and `decodeListFromBits` inverting
  `Computability.encodeFiniteSymbolBits` and `Computability.encodeListToBits`, proved computable in
  polynomial time (`computableInPolyTime_decodeListFromBits`).
- Re-encoding transfers (`computableInPolyTime_encode_id`, `computableInPolyTime_reencode_id`,
  `computableInPolyTime_of_encodeListToBits`).
- Polynomial-time `encodeHWList` indexed read and concatenation, and `encodeBitChunks` reversal.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability Turing

section InternalHelpers

private lemma cfgExt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterateBindSomeStep {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma existsIterateStep {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ} {m : ℕ}
    (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterateBindSomeStep f s hstep, hev]⟩

private lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  existsIterateStep h ⟨0, Nat.zero_le _, rfl⟩

private lemma existsIterateTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ) (L : List (Γ k₀)) (L' : List (Γ k₁))
    (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfgExt hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [(cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm]
  have hhalt : haltList tm L' = c₁ := cfgExt hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [(cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private def revTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (kSrc kDst : K)
    (tr : Γ kSrc → Γ kDst) (getOpt : σ → Option (Γ kDst)) (setOpt : Option (Γ kDst) → σ)
    (v₀ : σ) (d : Γ kDst) (lLoop : Λ) (onEmpty : Option Λ) : TM2.Stmt Γ Λ σ :=
  .pop kSrc (fun _ o ↦ setOpt (o.map tr))
    (.branch (fun s ↦ (getOpt s).isSome)
      (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
      (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

private lemma eval_revTransferStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (kSrc kDst : K) (hne : kSrc ≠ kDst) (tr : Γ kSrc → Γ kDst)
    (getOpt : σ → Option (Γ kDst)) (setOpt : Option (Γ kDst) → σ) (v₀ : σ)
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (d : Γ kDst) (lLoop : Λ) (onEmpty : Option Λ)
    (hM : M lLoop = revTransferStmt kSrc kDst tr getOpt setOpt v₀ d lLoop onEmpty)
    (S₀ : ∀ k, List (Γ k)) (u : List (Γ kSrc)) (acc : List (Γ kDst)) :
    ∃ s ≤ u.length + 1, (flip bind (TM2.step M))^[s]
      (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
      some ⟨onEmpty, v₀,
        Function.update (Function.update S₀ kSrc []) kDst (u.reverse.map tr ++ acc)⟩ := by
  have hstk : ∀ (a : List (Γ kSrc)) (b : List (Γ kDst)) (k : K),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases h1 : k = kSrc
    · subst h1; simp [hne]
    · by_cases h2 : k = kDst <;> [(subst h2; simp [h1]); simp [h1, h2]]
  induction u generalizing acc with
  | nil =>
    refine stepOne ?_; change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM]
    dsimp only [revTransferStmt, TM2.stepAux]; rw [Function.update_of_ne hne, Function.update_self]
    simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
      List.reverse_nil, List.map_nil, List.nil_append]
    cases onEmpty <;> exact congrArg some (cfgExt rfl rfl (hstk [] acc))
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine existsIterateStep ?_ (ih (tr x :: acc))
    change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM]
    dsimp only [revTransferStmt, TM2.stepAux]; rw [Function.update_of_ne hne, Function.update_self]
    simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
      Option.getD_some]
    refine congrArg some (cfgExt rfl rfl fun k ↦ ?_); dsimp only; by_cases hk : k = kDst
    · subst hk; rw [Function.update_self, Function.update_self, hstk (x :: xs) acc k,
        Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk (x :: xs) acc k,
        Function.update_of_ne hk]; rfl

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
    ⟨{ M with
         outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma hwListToBitChunks {M Γ : Type} [Finite Γ] (e : HWList M → List Γ) :
    ComputableInPolyTime (encodeHWList e) encodeBitChunks
      (fun ws : List (HWList M) ↦ ws.map fun w ↦ encodeListToBits (e w)) := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBitChunks) with ⟨Mid⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ Mid with
         outputsFun := fun ws ↦ by
           simpa [encodeHWList_def] using
             Mid.outputsFun (ws.map fun w ↦ encodeListToBits (e w)) }⟩

end InternalHelpers

/-! ### Section 1: Fixed-Width Bit Decoding and Re-Encoding Helpers -/

/-- Decodes a fixed-width bit chunk back into an element of finite alphabet `Γ`, returning
`none` if no symbol encodes to `chunk`. -/
noncomputable def decodeSymbolBits (Γ : Type*) [Finite Γ] (chunk : List Bool) : Option Γ :=
  let _ := Fintype.ofFinite Γ
  (List.finRange (Fintype.card Γ)).findSome? fun k ↦
    let x := (Fintype.equivFin Γ).symm k
    if encodeFiniteSymbolBits x = chunk then some x else none

/-- Definitional unfolding of `decodeSymbolBits`. -/
lemma decodeSymbolBits_def (Γ : Type*) [Finite Γ] (chunk : List Bool) :
    decodeSymbolBits Γ chunk =
      (let _ := Fintype.ofFinite Γ
      (List.finRange (Fintype.card Γ)).findSome? fun k ↦
        let x := (Fintype.equivFin Γ).symm k
        if encodeFiniteSymbolBits x = chunk then some x else none) := by rfl

private lemma findSome?_eq_some_of_unique {α β : Type*} (l : List α) (f : α → Option β) (y : β)
    (huniq : ∀ a z, f a = some z → z = y) (hex : ∃ a ∈ l, f a = some y) :
    l.findSome? f = some y := by
  induction l with
  | nil => rcases hex with ⟨_, ha, _⟩; cases ha
  | cons a as ih =>
    simp only [List.findSome?_cons]
    cases hfa : f a with
    | some z => exact congrArg some (huniq a z hfa)
    | none =>
      apply ih; rcases hex with ⟨b, hb, hfb⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · rw [hfb] at hfa; cases hfa
      · exact ⟨b, hmem, hfb⟩

/-- `decodeSymbolBits` is a left inverse to `encodeFiniteSymbolBits`. -/
@[simp, grind =]
theorem decodeSymbolBits_encodeFiniteSymbolBits {Γ : Type*} [Finite Γ] (x : Γ) :
    decodeSymbolBits Γ (encodeFiniteSymbolBits x) = some x := by
  let _ := Fintype.ofFinite Γ
  rw [decodeSymbolBits_def]; apply findSome?_eq_some_of_unique
  · intro k z hfz; dsimp only at hfz; split_ifs at hfz with heq
    · obtain rfl := Option.some.inj hfz; exact encodeFiniteSymbolBits_injective heq
  · refine ⟨Fintype.equivFin Γ x, List.mem_finRange _, ?_⟩; simp

/-- Decodes a bit list into `List Γ` by partitioning into blocks of length
`finiteSymbolBitWidth Γ` and skipping malformed chunks (discarding trailing incomplete bits). -/
noncomputable def decodeListFromBits (Γ : Type*) [Finite Γ] (bs : List Bool) : List Γ :=
  if _h : finiteSymbolBitWidth Γ ≤ bs.length then
    match decodeSymbolBits Γ (bs.take (finiteSymbolBitWidth Γ)) with
    | some x => x :: decodeListFromBits Γ (bs.drop (finiteSymbolBitWidth Γ))
    | none => decodeListFromBits Γ (bs.drop (finiteSymbolBitWidth Γ))
  else []
termination_by bs.length
decreasing_by all_goals (have hw := pos_finiteSymbolBitWidth Γ; rw [List.length_drop]; omega)

/-- Single-block unfolding equation for `decodeListFromBits`. -/
lemma decodeListFromBits_eq (Γ : Type*) [Finite Γ] (bs : List Bool) :
    decodeListFromBits Γ bs =
      if finiteSymbolBitWidth Γ ≤ bs.length then
        match decodeSymbolBits Γ (bs.take (finiteSymbolBitWidth Γ)) with
        | some x => x :: decodeListFromBits Γ (bs.drop (finiteSymbolBitWidth Γ))
        | none => decodeListFromBits Γ (bs.drop (finiteSymbolBitWidth Γ))
      else [] := by
  (conv_lhs => rw [decodeListFromBits]); simp only [dite_eq_ite]; rfl

/-- `decodeListFromBits` on an empty bit list is `[]`. -/
@[simp, grind =]
lemma decodeListFromBits_nil (Γ : Type*) [Finite Γ] : decodeListFromBits Γ [] = [] := by
  rw [decodeListFromBits_eq]; have hw := pos_finiteSymbolBitWidth Γ
  simp [show ¬ finiteSymbolBitWidth Γ ≤ 0 by omega]

/-- `decodeListFromBits` is a left inverse to `encodeListToBits`. -/
@[simp, grind =]
theorem decodeListFromBits_encodeListToBits {Γ : Type*} [Finite Γ] (L : List Γ) :
    decodeListFromBits Γ (encodeListToBits L) = L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [encodeListToBits_cons, decodeListFromBits_eq]
    have hx := length_encodeFiniteSymbolBits x
    have hle : finiteSymbolBitWidth Γ ≤ (encodeFiniteSymbolBits x ++ encodeListToBits xs).length :=
      by rw [List.length_append, hx]; omega
    simp only [hle, ↓reduceIte, List.take_left' hx, List.drop_left' hx,
      decodeSymbolBits_encodeFiniteSymbolBits, ih]

/-- Length of `decodeListFromBits Γ bs` never exceeds `bs.length`. -/
theorem length_decodeListFromBits_le (Γ : Type*) [Finite Γ] (bs : List Bool) :
    (decodeListFromBits Γ bs).length ≤ bs.length := by
  induction hn : bs.length using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    rw [decodeListFromBits_eq]; split_ifs with hle
    · have hw := pos_finiteSymbolBitWidth Γ
      have hsub := ih _ (by rw [List.length_drop]; omega) (bs.drop (finiteSymbolBitWidth Γ)) rfl
      cases decodeSymbolBits Γ (bs.take (finiteSymbolBitWidth Γ)) <;>
        · simp only [List.length_drop, List.length_cons] at hsub ⊢; omega
    · simp

section DecodeTM2

private abbrev DecΓ (Γ : Type) : Fin 3 → Type
  | 0 => Bool
  | 1 | 2 => Γ

private abbrev Decσ (Γ : Type) [Fintype Γ] :=
  Option (Option Γ) × Fin (finiteSymbolBitWidth Γ) × (Fin (finiteSymbolBitWidth Γ) → Bool)

private noncomputable def decodeReadStep (Γ : Type) [Fintype Γ] (s : Decσ Γ) :
    Option Bool → Decσ Γ
  | none => (none, ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false)
  | some b =>
    let w := finiteSymbolBitWidth Γ
    let buf' : Fin w → Bool := fun j ↦ if j = s.2.1 then b else s.2.2 j
    if h : s.2.1.1 + 1 < w then (some none, ⟨s.2.1.1 + 1, h⟩, buf')
    else (some (decodeSymbolBits Γ ((List.finRange w).map buf')),
      ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false)

private noncomputable def decodeProg (Γ : Type) [Fintype Γ] (dΓ : Γ) :
    Bool → TM2.Stmt (DecΓ Γ) Bool (Decσ Γ)
  | false => .pop 0 (decodeReadStep Γ) (.branch (fun s ↦ s.1.isSome)
      (.branch (fun s ↦ (s.1.getD none).isSome)
        (.push 1 (fun s ↦ (s.1.getD none).getD dΓ)
          (.load (fun s ↦ (none, s.2)) (.goto fun _ ↦ false)))
        (.load (fun s ↦ (none, s.2)) (.goto fun _ ↦ false)))
      (.load (fun _ ↦ (none, ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false))
        (.goto fun _ ↦ true)))
  | true => revTransferStmt (1 : Fin 3) (2 : Fin 3) id (fun s ↦ s.1.getD none)
      (fun o ↦ (o.map some, ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false))
      (none, ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false) dΓ true none

private def decodeCfg {Γ : Type} [Fintype Γ] (l : Option Bool)
    (idx : Fin (finiteSymbolBitWidth Γ)) (buf : Fin (finiteSymbolBitWidth Γ) → Bool)
    (u₀ : List Bool) (u₁ u₂ : List Γ) :
    TM2.Cfg (DecΓ Γ) Bool (Decσ Γ) :=
  ⟨l, (none, idx, buf), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

private lemma decodeProg_read (Γ : Type) [Fintype Γ] (dΓ : Γ) (pre u : List Bool)
    (hpre : pre.length < finiteSymbolBitWidth Γ) (idx : Fin (finiteSymbolBitWidth Γ))
    (hidx : idx.1 = pre.length) (buf : Fin (finiteSymbolBitWidth Γ) → Bool)
    (hbuf : ∀ j : Fin (finiteSymbolBitWidth Γ),
      (hj : j.1 < pre.length) → buf j = pre[j.1]'(by omega))
    (acc : List Γ) :
    ∃ s ≤ u.length + 1, (flip bind (TM2.step (decodeProg Γ dΓ)))^[s]
      (some (decodeCfg (some false) idx buf u acc [])) =
      some (decodeCfg (some true) ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
        [] ((decodeListFromBits Γ (pre ++ u)).reverse ++ acc) []) := by
  induction u generalizing pre idx buf acc with
  | nil =>
    have hnil : decodeListFromBits Γ (pre ++ []) = [] := by
      rw [List.append_nil, decodeListFromBits_eq]
      simp [show ¬ finiteSymbolBitWidth Γ ≤ pre.length by omega]
    rw [hnil, List.reverse_nil, List.nil_append]; refine stepOne ?_
    change some (TM2.stepAux (decodeProg Γ dΓ false) _ _) = _
    simp only [decodeProg, TM2.stepAux, decodeCfg, List.head?_nil, decodeReadStep,
      Option.isSome_none, Bool.cond_false]
    exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl)
  | cons b u ih =>
    rw [List.length_cons, Nat.add_right_comm]
    let pre' := pre ++ [b]
    let buf' : Fin (finiteSymbolBitWidth Γ) → Bool := fun j ↦ if j = idx then b else buf j
    have hbuf' : ∀ j : Fin (finiteSymbolBitWidth Γ), (hj : j.1 < pre'.length) →
        buf' j = pre'[j.1]'hj := fun j hj ↦ by
      dsimp only [buf']; by_cases hji : j = idx
      · subst hji; simp [pre', hidx]
      · have hjlt : j.1 < pre.length := by
          have : j.1 ≠ idx.1 := fun h ↦ hji (Fin.ext h)
          simp only [pre', List.length_append, List.length_cons, List.length_nil] at hj; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), hbuf j hjlt]
        simp [pre', List.getElem_append_left hjlt]
    by_cases hlt : idx.1 + 1 < finiteSymbolBitWidth Γ
    · have hstep : TM2.step (decodeProg Γ dΓ)
          (decodeCfg (some false) idx buf (b :: u) acc []) =
          some (decodeCfg (some false) ⟨idx.1 + 1, hlt⟩ buf' u acc []) := by
        change some (TM2.stepAux (decodeProg Γ dΓ false) _ _) = _
        simp only [decodeProg, TM2.stepAux, decodeCfg, List.head?_cons, decodeReadStep, hlt,
          ↓reduceDIte, Option.isSome_some, Option.isSome_none, Option.getD_some, Bool.cond_true,
          Bool.cond_false]
        exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl)
      have hrec := ih pre' (by simp [pre']; omega) ⟨idx.1 + 1, hlt⟩ (by simp [pre', hidx])
        buf' hbuf' acc
      rw [show pre' ++ u = pre ++ (b :: u) by simp [pre', List.append_assoc]] at hrec
      exact existsIterateStep hstep hrec
    · have hweq : pre'.length = finiteSymbolBitWidth Γ := by simp [pre']; omega
      have hchunk : (List.finRange (finiteSymbolBitWidth Γ)).map
          (fun j ↦ if j = idx then b else buf j) = pre' :=
        List.ext_getElem (by simp [hweq])
          fun k hk _ ↦ by
            simp only [List.getElem_map, List.getElem_finRange]
            exact hbuf' _ (by simp only [List.length_map, List.length_finRange] at hk; omega)
      have hdec : decodeListFromBits Γ (pre ++ (b :: u)) =
          match decodeSymbolBits Γ pre' with
          | some x => x :: decodeListFromBits Γ u | none => decodeListFromBits Γ u := by
        rw [show pre ++ (b :: u) = pre' ++ u by simp [pre', List.append_assoc],
          decodeListFromBits_eq]
        have hle : finiteSymbolBitWidth Γ ≤ (pre' ++ u).length := by
          rw [List.length_append, hweq]; exact Nat.le_add_right _ _
        simp only [hle, ↓reduceIte, List.take_left' hweq, List.drop_left' hweq]
        rfl
      rw [hdec]; cases hsym : decodeSymbolBits Γ pre' with
      | none =>
        have hstep : TM2.step (decodeProg Γ dΓ)
            (decodeCfg (some false) idx buf (b :: u) acc []) =
            some (decodeCfg (some false) ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
              u acc []) := by
          change some (TM2.stepAux (decodeProg Γ dΓ false) _ _) = _
          dsimp only [decodeProg, TM2.stepAux, decodeCfg, List.head?_cons, decodeReadStep]
          simp only [hlt, ↓reduceDIte, hchunk, hsym, Option.isSome_some]
          exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have hrec := ih [] (pos_finiteSymbolBitWidth Γ) ⟨0, pos_finiteSymbolBitWidth Γ⟩ rfl
          (fun _ ↦ false) (fun _ h ↦ by simp at h) acc
        rw [List.nil_append] at hrec; exact existsIterateStep hstep hrec
      | some x =>
        have hstep : TM2.step (decodeProg Γ dΓ)
            (decodeCfg (some false) idx buf (b :: u) acc []) =
            some (decodeCfg (some false) ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
              u (x :: acc) []) := by
          change some (TM2.stepAux (decodeProg Γ dΓ false) _ _) = _
          dsimp only [decodeProg, TM2.stepAux, decodeCfg, List.head?_cons, decodeReadStep]
          simp only [hlt, ↓reduceDIte, hchunk, hsym, Option.isSome_some, Option.getD_some,
            Bool.cond_true]
          exact congrArg some (cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have hrec := ih [] (pos_finiteSymbolBitWidth Γ) ⟨0, pos_finiteSymbolBitWidth Γ⟩ rfl
          (fun _ ↦ false) (fun _ h ↦ by simp at h) (x :: acc)
        rw [List.nil_append] at hrec
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact existsIterateStep hstep hrec

end DecodeTM2

/-- Fixed-width bit decoding `decodeListFromBits Γ : List Bool → List Γ` is computable in
polynomial (linear) time for every finite alphabet `Γ`. -/
theorem computableInPolyTime_decodeListFromBits (Γ : Type) [Finite Γ] :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Γ → List Γ)
      (decodeListFromBits Γ) := by
  let _ := Fintype.ofFinite Γ
  by_cases hne : Nonempty Γ
  · obtain ⟨dΓ⟩ := hne
    let v₀ : Decσ Γ := (none, ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false)
    let M : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Γ → List Γ)
        (decodeListFromBits Γ) :=
      { tm := { K := Fin 3, k₀ := 0, k₁ := 2, Γ := DecΓ Γ,
                  Λ := Bool, main := false, σ := Decσ Γ, initialState := v₀,
                  Γk₀Fin := inferInstanceAs (Fintype Bool), m := decodeProg Γ dΓ }
        inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Γ
        time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
        outputsFun := fun L ↦ by
          have hev : ∃ s ≤ 2 * L.length + 2, (flip bind (TM2.step (decodeProg Γ dΓ)))^[s]
              (some (decodeCfg (some false) ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
                L [] [])) =
              some (decodeCfg none ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
                [] [] (decodeListFromBits Γ L)) := by
            have h1 := decodeProg_read Γ dΓ [] L (pos_finiteSymbolBitWidth Γ)
              ⟨0, pos_finiteSymbolBitWidth Γ⟩ rfl (fun _ ↦ false) (fun _ h ↦ by simp at h) []
            rw [List.nil_append, List.append_nil] at h1
            let emptyStk : ∀ k : Fin 3, List (DecΓ Γ k) := fun _ ↦ []
            have h2 := eval_revTransferStmt (decodeProg Γ dΓ) (1 : Fin 3) (2 : Fin 3)
              (by decide) id (fun s ↦ s.1.getD none)
              (fun o ↦ (o.map some, ⟨0, pos_finiteSymbolBitWidth Γ⟩, fun _ ↦ false))
              v₀ (fun _ ↦ rfl) rfl dΓ true none rfl
              emptyStk (decodeListFromBits Γ L).reverse []
            rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
            rw [show decodeCfg (some true) ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
                  [] (decodeListFromBits Γ L).reverse [] =
                ⟨some true, v₀, Function.update (Function.update emptyStk 1
                  (decodeListFromBits Γ L).reverse) 2 []⟩
              from cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
            rw [show (⟨none, v₀, Function.update (Function.update emptyStk 1 []) 2
                  (decodeListFromBits Γ L)⟩ : TM2.Cfg (DecΓ Γ) Bool (Decσ Γ)) =
                decodeCfg none ⟨0, pos_finiteSymbolBitWidth Γ⟩ (fun _ ↦ false)
                  [] [] (decodeListFromBits Γ L)
              from cfgExt rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
            rcases existsIterateTrans h1 h2 with ⟨s, hs, h⟩
            have := length_decodeListFromBits_le Γ L
            exact ⟨s, hs.trans (by omega), h⟩
          have hmi : L.map (Equiv.refl Bool).invFun = L := List.map_id L
          have hmo : (decodeListFromBits Γ L).map (Equiv.refl Γ).invFun =
              decodeListFromBits Γ L := List.map_id _
          dsimp only [id_eq]; rw [hmi, hmo]
          refine TM2OutputsInTime.mono
            (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (DecΓ Γ)
              (inferInstanceAs (Fintype Bool)) Bool _ false (Decσ Γ) _ v₀ (decodeProg Γ dΓ)
              L (decodeListFromBits Γ L) (2 * L.length + 2) _ _
              ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
              ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩
              hev) (by simp) }
    exact computableInPolyTime_iff.mpr ⟨M⟩
  · have hempty : ∀ bs : List Bool, decodeListFromBits Γ bs = [] := fun bs ↦ by
      induction hn : bs.length using Nat.strong_induction_on generalizing bs with
      | ind n ih =>
        rw [decodeListFromBits_eq]; split_ifs with hle
        · have hnone : decodeSymbolBits Γ (bs.take (finiteSymbolBitWidth Γ)) = none := by
            rw [decodeSymbolBits_def]; simp [Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hne ⟨x⟩⟩]
          rw [hnone]
          exact ih _ (by rw [List.length_drop]; have := pos_finiteSymbolBitWidth Γ; omega) _ rfl
        · rfl
    exact (pconst ([] : List Γ)).of_eq fun bs ↦ (hempty bs).symm

/-- Re-encoding transfer into target alphabet `id` from `ea`. -/
theorem computableInPolyTime_encode_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea (id : List αΓ → List αΓ) ea :=
  (computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl

/-- Re-encoding transfer from target encoding `(id : List βΓ → List βΓ)` back to `eb`. -/
theorem computableInPolyTime_reencode_id {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun a ↦ eb (f a))) :
    ComputableInPolyTime ea eb f :=
  reencodeTarget hf fun _ ↦ rfl

/-- Polynomial-time computability of `f : α → β` into arbitrary finite target alphabet `βΓ` from
polynomial-time computability of `a ↦ encodeListToBits (eb (f a))`. -/
theorem computableInPolyTime_of_encodeListToBits {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeListToBits (eb (f a)))) :
    ComputableInPolyTime ea eb f :=
  computableInPolyTime_reencode_id
    ((h.comp (computableInPolyTime_decodeListFromBits βΓ)).of_eq fun a ↦
      decodeListFromBits_encodeListToBits (eb (f a)))

/-- Indexed read `p ↦ p.1.getD p.2 (.atom falseAtom)` under `encodeHWList e` is computable in
polynomial time. -/
theorem computableInPolyTime_encodeHWList_getD {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) :
    ComputableInPolyTime (encodeProdList (encodeHWList e) unaryUnit) e
      (fun p ↦ p.1.getD p.2 (.atom falseAtom)) := by
  let enc := encodeProdList (encodeHWList e) unaryUnit
  have hraw := hwListToBitChunks e
  have hlen : ComputableInPolyTime enc unaryUnit (fun p : List (HWList M) × ℕ ↦ p.1.length) :=
    (pfst.comp (hraw.comp computableInPolyTime_bitChunks_length)).of_eq fun p ↦ by simp
  have hlt : ComputableInPolyTime enc encodeBool (fun p : List (HWList M) × ℕ ↦
      decide (p.2 < p.1.length)) :=
    (psnd.prodMk hlen).comp computableInPolyTime_lt_unary
  have hget : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List (HWList M) × ℕ ↦ (p.1.map fun w ↦ encodeListToBits (e w)).getD p.2 []) :=
    ((pfst.comp hraw).prodMk psnd).comp computableInPolyTime_bitChunks_getD
  refine computableInPolyTime_of_encodeListToBits
    ((ComputableInPolyTime.ite hlt hget (pconst (encodeListToBits (e (.atom falseAtom))))).of_eq
      fun ⟨ws, i⟩ ↦ ?_)
  dsimp only; split_ifs with hi
  · rw [decide_eq_true_eq] at hi; simp [List.getD_eq_getElem?_getD, hi]
  · simp only [decide_eq_true_eq, not_lt] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- Concatenation `p ↦ p.1 ++ p.2` under `encodeHWList e` is computable in polynomial time. -/
theorem computableInPolyTime_encodeHWList_append {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) :
    ComputableInPolyTime (encodeProdList (encodeHWList e) (encodeHWList e)) (encodeHWList e)
      (fun p ↦ p.1 ++ p.2) := by
  have hraw := hwListToBitChunks e
  have hcat := ((pfst.comp hraw).prodMk (psnd.comp hraw)).comp computableInPolyTime_bitChunks_append
  rcases computableInPolyTime_iff.mp hcat with ⟨Mcat⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ Mcat with
         outputsFun := fun p ↦ by
           simpa [encodeHWList_def, List.map_append] using Mcat.outputsFun p }⟩

/-- Reversing `List (List Bool)` under `encodeBitChunks` is computable in polynomial time. -/
theorem computableInPolyTime_bitChunks_reverse :
    ComputableInPolyTime encodeBitChunks encodeBitChunks List.reverse := by
  have hlen := computableInPolyTime_bitChunks_length
  have helem : ComputableInPolyTime (encodeProdList encodeBitChunks unaryUnit)
      (id : List Bool → List Bool) (fun q : List (List Bool) × ℕ ↦
        q.1.getD (q.1.length - 1 - q.2) []) :=
    (pfst.prodMk ((((pfst.comp hlen).prodMk (pconst 1)).comp
      computableInPolyTime_sub_unary).prodMk psnd |>.comp computableInPolyTime_sub_unary)).comp
      computableInPolyTime_bitChunks_getD
  refine (hlen.build_bitChunks helem).of_eq fun xss ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
  simp [List.getD_eq_getElem?_getD, show xss.length - 1 - i < xss.length by omega]

end Papers.arxiv_2407_02515
