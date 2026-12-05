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

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.BitChunkList

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Tactic.FinCases
import Papers.arxiv_2407_02515.BitDecoding

/-!
# Clocked Totalization of Polynomial-Time Multi-Stack Turing Machines

Totalizes any polynomial-time computable function `ComputableInPolyTime ea eb f` onto raw input
codewords via clocked `TM2` simulation:

- `exists_raw_of_computableInPolyTime`: produces a total polynomial-time machine
  `fRaw : List αΓ → List βΓ` agreeing with `eb (f a)` on all valid inputs `ea a`.
- `exists_rawBits_of_computableInPolyTime`: bit-serialized variant producing a total
  `List Bool → List Bool` polynomial-time map matching `encodeListToBits (eb (f a))` on all
  `encodeListToBits (ea a)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability Turing

section ClockedHelpers

private lemma cfgExt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterateBindSomeStep {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma iterateBindNone {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply]; exact ih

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

end ClockedHelpers

section ClockedTM2

private def evalTM2Steps (tm : FinTM2) : ℕ → tm.Cfg → Option tm.Cfg
  | 0, c => match c.l with | none => some c | some _ => none
  | t + 1, c => match c.l with | none => some c | some _ => (tm.step c).bind (evalTM2Steps tm t)

private lemma evalTM2Steps_zero_some (tm : FinTM2) (l : tm.Λ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) : evalTM2Steps tm 0 ⟨some l, v, S⟩ = none := rfl

private lemma evalTM2Steps_succ_some (tm : FinTM2) (t : ℕ) (l : tm.Λ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    evalTM2Steps tm (t + 1) ⟨some l, v, S⟩ =
      (tm.step ⟨some l, v, S⟩).bind (evalTM2Steps tm t) := rfl

private lemma evalTM2Steps_of_none (tm : FinTM2) (t : ℕ) (c : tm.Cfg) (hc : c.l = none) :
    evalTM2Steps tm t c = some c := by cases t <;> simp [evalTM2Steps, hc]

private lemma evalTM2Steps_of_evals {tm : FinTM2} {s t : ℕ} {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[s] (some c) = some c') (hc' : c'.l = none) (hst : s ≤ t) :
    evalTM2Steps tm t c = some c' := by
  induction s generalizing t c with
  | zero => obtain rfl : c = c' := Option.some.inj h; cases t <;> simp [evalTM2Steps, hc']
  | succ s ih =>
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at h; change (flip bind tm.step)^[s] none = some c' at h
      rw [iterateBindNone] at h; cases h
    · have hstep : tm.step ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) := rfl
      rw [iterateBindSomeStep tm.step s hstep] at h
      simp only [evalTM2Steps, hstep]; exact ih h (by omega)

private abbrev clockΓ (tm : FinTM2) (αΓ βΓ : Type) : tm.K ⊕ Fin 5 → Type
  | .inl k => tm.Γ k | .inr 0 => αΓ ⊕ Unit | .inr 1 => αΓ
  | .inr 2 => Unit | .inr 3 => βΓ | .inr 4 => βΓ

private abbrev ClockΛ (tm : FinTM2) (N : ℕ) := tm.Λ ⊕ (Fin 6 ⊕ Fin N)
private abbrev Clockσ (tm : FinTM2) (αΓ βΓ : Type) :=
  tm.σ × tm.Λ × Option (αΓ ⊕ Unit) × Option (tm.Γ tm.k₀) × Option βΓ × Bool

private def clockLiftStmt (tm : FinTM2) {αΓ βΓ : Type} (N : ℕ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (clockΓ tm αΓ βΓ) (ClockΛ tm N) (Clockσ tm αΓ βΓ)
  | .push k f q => .push (.inl k) (fun s ↦ f s.1) (clockLiftStmt tm N q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (clockLiftStmt tm N q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (clockLiftStmt tm N q)
  | .load a q => .load (fun s ↦ (a s.1, s.2)) (clockLiftStmt tm N q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c s.1) (clockLiftStmt tm N q₁) (clockLiftStmt tm N q₂)
  | .goto l =>
    .load (fun s ↦ (s.1, l s.1, none, none, none, false)) (.goto fun _ ↦ .inr (.inl 2))
  | .halt =>
    .load (fun _ ↦ (tm.initialState, tm.main, none, none, none, false))
      (.goto fun _ ↦ .inr (.inl 3))

private def drainLbl {tm : FinTM2} (N i : ℕ) : ClockΛ tm N :=
  if h : i < N then .inr (.inr ⟨i, h⟩) else .inr (.inl 5)

private def popDrainStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K)
    (getFlag : σ → Bool) (setFlag : Bool → σ) (v₀ : σ) (lLoop nxt : Λ) : TM2.Stmt Γ Λ σ :=
  .pop k (fun _ o ↦ setFlag o.isSome)
    (.branch getFlag (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ nxt)))

private lemma eval_popDrainStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (k : K) (getFlag : σ → Bool) (setFlag : Bool → σ) (v₀ : σ)
    (htrue : getFlag (setFlag true) = true) (hfalse : getFlag (setFlag false) = false)
    (lLoop nxt : Λ) (hM : M lLoop = popDrainStmt k getFlag setFlag v₀ lLoop nxt)
    (S₀ : ∀ j, List (Γ j)) (u : List (Γ k)) :
    ∃ s ≤ u.length + 1, (flip bind (TM2.step M))^[s]
      (some ⟨some lLoop, v₀, Function.update S₀ k u⟩) =
      some ⟨some nxt, v₀, Function.update S₀ k []⟩ := by
  induction u with
  | nil =>
    refine stepOne ?_; change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM]
    simp only [popDrainStmt, TM2.stepAux, Function.update_self, List.head?_nil,
      Option.isSome_none, hfalse, Bool.cond_false, List.tail_nil]
    exact congrArg some (cfgExt rfl rfl fun j ↦ by
      by_cases hj : j = k <;> [(subst hj; simp); simp [Function.update_of_ne hj]])
  | cons _ _ ih =>
    rw [List.length_cons, Nat.add_right_comm]; refine existsIterateStep ?_ ih
    change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM]
    simp only [popDrainStmt, TM2.stepAux, Function.update_self, List.head?_cons,
      Option.isSome_some, htrue, Bool.cond_true, List.tail_cons]
    exact congrArg some (cfgExt rfl rfl fun j ↦ by
      by_cases hj : j = k <;> [(subst hj; simp); simp [Function.update_of_ne hj]])

private def clockProg {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) [Fintype M.tm.K] (dα : αΓ) (dβ : βΓ)
    (eK : M.tm.K ≃ Fin (Fintype.card M.tm.K)) :
    ClockΛ M.tm (Fintype.card M.tm.K) →
      TM2.Stmt (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm (Fintype.card M.tm.K)) (Clockσ M.tm αΓ βΓ)
  | .inl l => clockLiftStmt M.tm (Fintype.card M.tm.K) (M.tm.m l)
  | .inr (.inl 0) => .pop (.inr 0) (fun s o ↦ (s.1, s.2.1, o, none, none, false))
      (.branch (fun s ↦ s.2.2.1.isSome)
        (.branch (fun s ↦ match s.2.2.1 with | some (.inl _) => true | _ => false)
          (.push (.inr 1) (fun s ↦ match s.2.2.1 with | some (.inl a) => a | _ => dα)
            (.load (fun s ↦ (s.1, s.2.1, none, none, none, false))
              (.goto fun _ ↦ .inr (.inl 0))))
          (.push (.inr 2) (fun _ ↦ ())
            (.load (fun s ↦ (s.1, s.2.1, none, none, none, false))
              (.goto fun _ ↦ .inr (.inl 0)))))
        (.load (fun s ↦ (s.1, s.2.1, none, none, none, false)) (.goto fun _ ↦ .inr (.inl 1))))
  | .inr (.inl 1) => revTransferStmt (.inr 1) (.inl M.tm.k₀) M.inputAlphabet.symm
      (fun s ↦ s.2.2.2.1) (fun o ↦ (M.tm.initialState, M.tm.main, none, o, none, false))
      (M.tm.initialState, M.tm.main, none, none, none, false)
      (M.inputAlphabet.symm dα) (.inr (.inl 1)) (some (.inr (.inl 2)))
  | .inr (.inl 2) => .pop (.inr 2) (fun s o ↦ (s.1, s.2.1, none, none, none, o.isSome))
      (.branch (fun s ↦ s.2.2.2.2.2)
        (.load (fun s ↦ (s.1, s.2.1, none, none, none, false)) (.goto fun s ↦ .inl s.2.1))
        (.load (fun _ ↦ (M.tm.initialState, M.tm.main, none, none, none, false))
          (.goto fun _ ↦ .inr (.inl 4))))
  | .inr (.inl 3) => revTransferStmt (.inl M.tm.k₁) (.inr 3) M.outputAlphabet
      (fun s ↦ s.2.2.2.2.1) (fun o ↦ (M.tm.initialState, M.tm.main, none, none, o, false))
      (M.tm.initialState, M.tm.main, none, none, none, false)
      dβ (.inr (.inl 3)) (some (.inr (.inl 4)))
  | .inr (.inl 4) => popDrainStmt (.inr 2) (fun s ↦ s.2.2.2.2.2)
      (fun b ↦ (M.tm.initialState, M.tm.main, none, none, none, b))
      (M.tm.initialState, M.tm.main, none, none, none, false)
      (.inr (.inl 4)) (drainLbl (Fintype.card M.tm.K) 0)
  | .inr (.inl 5) => revTransferStmt (.inr 3) (.inr 4) id
      (fun s ↦ s.2.2.2.2.1) (fun o ↦ (M.tm.initialState, M.tm.main, none, none, o, false))
      (M.tm.initialState, M.tm.main, none, none, none, false)
      dβ (.inr (.inl 5)) none
  | .inr (.inr i) => popDrainStmt (.inl (eK.symm i)) (fun s ↦ s.2.2.2.2.2)
      (fun b ↦ (M.tm.initialState, M.tm.main, none, none, none, b))
      (M.tm.initialState, M.tm.main, none, none, none, false)
      (.inr (.inr i)) (drainLbl (Fintype.card M.tm.K) (i.1 + 1))

private def clockStk {tm : FinTM2} {αΓ βΓ : Type} (S : ∀ k, List (tm.Γ k))
    (u₀ : List (αΓ ⊕ Unit)) (u₁ : List αΓ) (t : ℕ) (u₃ u₄ : List βΓ) :
    ∀ k', List (clockΓ tm αΓ βΓ k')
  | .inl k => S k | .inr 0 => u₀ | .inr 1 => u₁
  | .inr 2 => List.replicate t () | .inr 3 => u₃ | .inr 4 => u₄

private def clockCfg {tm : FinTM2} [Fintype tm.K] (αΓ βΓ : Type)
    (l : Option (ClockΛ tm (Fintype.card tm.K))) (v : tm.σ) (nxt : tm.Λ)
    (S : ∀ k, List (tm.Γ k)) (u₀ : List (αΓ ⊕ Unit)) (u₁ : List αΓ) (t : ℕ)
    (u₃ u₄ : List βΓ) :
    TM2.Cfg (clockΓ tm αΓ βΓ) (ClockΛ tm (Fintype.card tm.K)) (Clockσ tm αΓ βΓ) :=
  ⟨l, (v, nxt, none, none, none, false), clockStk S u₀ u₁ t u₃ u₄⟩

private lemma clockCfg_ext {tm : FinTM2} [Fintype tm.K] (αΓ βΓ : Type)
    {l₁ l₂ : Option (ClockΛ tm (Fintype.card tm.K))} {v₁ v₂ : tm.σ} {n₁ n₂ : tm.Λ}
    {S₁ S₂ : ∀ k, List (tm.Γ k)} {u₀₁ u₀₂ : List (αΓ ⊕ Unit)} {u₁₁ u₁₂ : List αΓ}
    {t₁ t₂ : ℕ} {u₃₁ u₃₂ u₄₁ u₄₂ : List βΓ} (hl : l₁ = l₂) (hv : v₁ = v₂) (hn : n₁ = n₂)
    (hs : ∀ k, S₁ k = S₂ k) (h0 : u₀₁ = u₀₂) (h1 : u₁₁ = u₁₂) (ht : t₁ = t₂) (h3 : u₃₁ = u₃₂)
    (h4 : u₄₁ = u₄₂) :
    clockCfg αΓ βΓ l₁ v₁ n₁ S₁ u₀₁ u₁₁ t₁ u₃₁ u₄₁ =
      clockCfg αΓ βΓ l₂ v₂ n₂ S₂ u₀₂ u₁₂ t₂ u₃₂ u₄₂ := by
  subst hv hn h0 h1 ht h3 h4
  exact cfgExt hl rfl fun | .inl k => hs k | .inr j => by fin_cases j <;> rfl

private lemma stepAux_clockLiftStmt {tm : FinTM2} [Fintype tm.K] [DecidableEq tm.K] (αΓ βΓ : Type)
    (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (nxt : tm.Λ) (S : ∀ k, List (tm.Γ k))
    (t : ℕ) :
    TM2.stepAux (clockLiftStmt tm (Fintype.card tm.K) stmt)
        (v, nxt, none, none, none, false)
        (clockStk S ([] : List (αΓ ⊕ Unit)) [] t ([] : List βΓ) []) =
      match (TM2.stepAux stmt v S).l with
      | some l' =>
        clockCfg αΓ βΓ (some (.inr (.inl 2))) (TM2.stepAux stmt v S).var l'
          (TM2.stepAux stmt v S).stk [] [] t [] []
      | none =>
        clockCfg αΓ βΓ (some (.inr (.inl 3))) tm.initialState tm.main
          (TM2.stepAux stmt v S).stk [] [] t [] [] := by
  induction stmt generalizing v S with
  | push k f q ih =>
    simp only [clockLiftStmt, TM2.stepAux]; dsimp only [clockStk]
    have hstk : Function.update (clockStk S ([] : List (αΓ ⊕ Unit)) ([] : List αΓ) t
        ([] : List βΓ) []) (.inl k) (f v :: S k) =
        clockStk (Function.update S k (f v :: S k)) [] [] t [] [] := by
      funext j; rcases j with k' | j
      · by_cases hk : k' = k
        · subst hk; simp [clockStk]
        · simp [clockStk, Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h)),
            Function.update_of_ne hk]
      · fin_cases j <;> rfl
    rw [hstk]; exact ih v _
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [clockLiftStmt, TM2.stepAux]; dsimp only [clockStk]
    have hstk : Function.update (clockStk S ([] : List (αΓ ⊕ Unit)) ([] : List αΓ) t
        ([] : List βΓ) []) (.inl k) (S k).tail =
        clockStk (Function.update S k (S k).tail) [] [] t [] [] := by
      funext j; rcases j with k' | j
      · by_cases hk : k' = k
        · subst hk; simp [clockStk]
        · simp [clockStk, Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h)),
            Function.update_of_ne hk]
      · fin_cases j <;> rfl
    rw [hstk]; exact ih (f v (S k).head?) _
  | load a q ih => exact ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [clockLiftStmt, TM2.stepAux]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => rfl
  | halt => rfl

private lemma clockProg_phase01 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) [Fintype M.tm.K] [DecidableEq M.tm.K]
    (dα : αΓ) (dβ : βΓ) (eK : M.tm.K ≃ Fin (Fintype.card M.tm.K)) (L : List αΓ) (t : ℕ) :
    let W : List (αΓ ⊕ Unit) := encodeProdList (id : List αΓ → List αΓ) unaryUnit (L, t)
    ∃ s ≤ 2 * L.length + t + 2, (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
      (some (clockCfg αΓ βΓ (some (.inr (.inl 0))) M.tm.initialState M.tm.main
        (fun _ ↦ []) W [] 0 [] [])) =
      some (clockCfg αΓ βΓ (some (.inr (.inl 2))) M.tm.initialState M.tm.main
        (initList M.tm (L.map M.inputAlphabet.invFun)).stk [] [] t [] []) := by
  have hp0 : ∀ (u₀ : List (αΓ ⊕ Unit)) (u₁ : List αΓ) (t' : ℕ), ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
        (some (clockCfg αΓ βΓ (some (.inr (.inl 0))) M.tm.initialState M.tm.main
          (fun _ ↦ []) u₀ u₁ t' [] [])) =
        some (clockCfg αΓ βΓ (some (.inr (.inl 1))) M.tm.initialState M.tm.main (fun _ ↦ []) []
          ((u₀.filterMap Sum.getLeft?).reverse ++ u₁)
          (t' + (u₀.filterMap Sum.getRight?).length) [] []) := fun u₀ ↦ by
    induction u₀ with
    | nil =>
      intro _ _; refine stepOne ?_
      change some (TM2.stepAux (clockProg M dα dβ eK (.inr (.inl 0))) _ _) = _
      dsimp only [clockProg, TM2.stepAux, clockCfg, clockStk]
      simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        List.filterMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
      exact congrArg some (cfgExt rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [clockStk])
    | cons ch cs ih =>
      intro u₁ t'; rw [List.length_cons, Nat.add_right_comm]; rcases ch with a | ⟨⟩
      · simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        refine existsIterateStep ?_ (ih (a :: u₁) t')
        change some (TM2.stepAux (clockProg M dα dβ eK (.inr (.inl 0))) _ _) = _
        dsimp only [clockProg, TM2.stepAux, clockCfg, clockStk]
        simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfgExt rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> simp [clockStk])
      · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.length_cons]
        rw [show t' + ((cs.filterMap Sum.getRight?).length + 1) =
          (t' + 1) + (cs.filterMap Sum.getRight?).length by omega]
        refine existsIterateStep ?_ (ih u₁ (t' + 1))
        change some (TM2.stepAux (clockProg M dα dβ eK (.inr (.inl 0))) _ _) = _
        dsimp only [clockProg, TM2.stepAux, clockCfg, clockStk]
        simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfgExt rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> simp [clockStk, List.replicate_succ])
  intro W; have h0 := hp0 W [] 0
  have hrepL : (List.replicate t (Sum.inr () : αΓ ⊕ Unit)).filterMap Sum.getLeft? = [] := by
    rw [List.filterMap_replicate]; rfl
  have hWL : W.filterMap Sum.getLeft? = L := by
    simp [W, encodeProdList_apply, unaryUnit_def, List.filterMap_append, List.filterMap_map,
      hrepL, Function.comp_def, Sum.getLeft?_inl]
  have hrep : (List.replicate t (Sum.inr () : αΓ ⊕ Unit)).filterMap Sum.getRight? =
      List.replicate t () := by
    rw [List.filterMap_replicate]; rfl
  have hWt : (W.filterMap Sum.getRight?).length = t := by
    simp [W, encodeProdList_apply, unaryUnit_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def, Sum.getRight?_inl, hrep]
  rw [hWL, hWt, List.append_nil, Nat.zero_add] at h0
  have h1 := eval_revTransferStmt (clockProg M dα dβ eK)
    (.inr 1 : M.tm.K ⊕ Fin 5) (.inl M.tm.k₀ : M.tm.K ⊕ Fin 5) (by simp)
    M.inputAlphabet.symm (fun s ↦ s.2.2.2.1)
    (fun o ↦ (M.tm.initialState, M.tm.main, none, o, none, false))
    (M.tm.initialState, M.tm.main, none, none, none, false) (fun _ ↦ rfl) rfl
    (M.inputAlphabet.symm dα) (.inr (.inl 1)) (some (.inr (.inl 2))) rfl
    (clockStk (fun _ ↦ []) ([] : List (αΓ ⊕ Unit)) [] t ([] : List βΓ) []) L.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
  rw [show (⟨some (.inr (.inl 1)), (M.tm.initialState, M.tm.main, none, none, none, false),
        Function.update (Function.update (clockStk (fun _ ↦ []) ([] : List (αΓ ⊕ Unit))
          [] t ([] : List βΓ) []) (.inr 1) L.reverse) (.inl M.tm.k₀) []⟩ :
        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm (Fintype.card M.tm.K)) (Clockσ M.tm αΓ βΓ)) =
      clockCfg αΓ βΓ (some (.inr (.inl 1))) M.tm.initialState M.tm.main (fun _ ↦ [])
        [] L.reverse t [] []
    from cfgExt rfl rfl fun
      | .inl k => by
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [clockCfg, clockStk]
        · simp [clockCfg, clockStk, Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at h1
  rw [show (⟨some (.inr (.inl 2)), (M.tm.initialState, M.tm.main, none, none, none, false),
        Function.update (Function.update (clockStk (fun _ ↦ []) ([] : List (αΓ ⊕ Unit))
          [] t ([] : List βΓ) []) (.inr 1) []) (.inl M.tm.k₀) (L.map M.inputAlphabet.symm)⟩ :
        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm (Fintype.card M.tm.K)) (Clockσ M.tm αΓ βΓ)) =
      clockCfg αΓ βΓ (some (.inr (.inl 2))) M.tm.initialState M.tm.main
        (initList M.tm (L.map M.inputAlphabet.invFun)).stk [] [] t [] []
    from cfgExt rfl rfl fun
      | .inl k => by
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [clockCfg, clockStk, initList]
        · simp [clockCfg, clockStk, initList, hk]
      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at h1
  rcases existsIterateTrans h0 h1 with ⟨s, hs, hev⟩
  have hWlen : W.length = L.length + t := by simp [W, unaryUnit_def]
  exact ⟨s, by rw [hWlen] at hs; omega, hev⟩

private lemma clockProg_sim_aux {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) [Fintype M.tm.K] [DecidableEq M.tm.K]
    (dα : αΓ) (dβ : βΓ) (eK : M.tm.K ≃ Fin (Fintype.card M.tm.K)) (t : ℕ)
    (v : M.tm.σ) (l' : M.tm.Λ) (S : ∀ k, List (M.tm.Γ k))
    (b : ℕ) (hb : ∀ k, (S k).length ≤ b) :
    ∃ s ≤ 2 * t + 1, ∃ (lbl : Fin 6) (t' : ℕ) (S_fin : ∀ k, List (M.tm.Γ k)),
      t' ≤ t ∧ (∀ k, (S_fin k).length ≤ b + t * M.tm.stepPushBound) ∧
      ((lbl = 3 ∧ ∃ c_end, evalTM2Steps M.tm t ⟨some l', v, S⟩ = some c_end ∧
          c_end.stk = S_fin) ∨
        (lbl = 4 ∧ evalTM2Steps M.tm t ⟨some l', v, S⟩ = none ∧ t' = 0)) ∧
      (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
        (some (clockCfg αΓ βΓ (some (.inr (.inl 2))) v l' S [] [] t [] [])) =
        some (clockCfg αΓ βΓ (some (.inr (.inl lbl))) M.tm.initialState M.tm.main
          S_fin [] [] t' [] []) := by
  induction t generalizing v l' S b with
  | zero =>
    refine ⟨1, by omega, 4, 0, S, le_rfl, fun k ↦ by simpa using hb k,
      Or.inr ⟨rfl, evalTM2Steps_zero_some M.tm l' v S, rfl⟩, ?_⟩
    change some (TM2.stepAux (clockProg M dα dβ eK (.inr (.inl 2))) _ _) = _
    dsimp only [clockProg, TM2.stepAux, clockCfg, clockStk]
    simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.tail_nil]
    exact congrArg some (cfgExt rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [clockStk])
  | succ t ih =>
    have hclk : TM2.step (clockProg M dα dβ eK)
        (clockCfg αΓ βΓ (some (.inr (.inl 2))) v l' S [] [] (t + 1) [] []) =
        some (clockCfg αΓ βΓ (some (.inl l')) v l' S [] [] t [] []) := by
      change some (TM2.stepAux (clockProg M dα dβ eK (.inr (.inl 2))) _ _) = _
      dsimp only [clockProg, TM2.stepAux, clockCfg, clockStk]
      simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      exact congrArg some (cfgExt rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [clockStk])
    set c₁ : M.tm.Cfg := TM2.stepAux (M.tm.m l') v S
    have hstep_sim : M.tm.step ⟨some l', v, S⟩ = some c₁ := by
      simp only [FinTM2.step, TM2.step]
      exact congrArg (fun d ↦ some (@TM2.stepAux M.tm.K M.tm.Γ M.tm.Λ M.tm.σ d (M.tm.m l') v S))
        (Subsingleton.elim _ _)
    have hstep_lift : TM2.step (clockProg M dα dβ eK)
        (clockCfg αΓ βΓ (some (.inl l')) v l' S [] [] t [] []) =
        some (match c₁.l with
          | some l₁ => clockCfg αΓ βΓ (some (.inr (.inl 2))) c₁.var l₁ c₁.stk [] [] t [] []
          | none => clockCfg αΓ βΓ (some (.inr (.inl 3))) M.tm.initialState M.tm.main
              c₁.stk [] [] t [] []) := by
      change some (TM2.stepAux (clockProg M dα dβ eK (.inl l')) _ _) = _
      dsimp only [clockProg, c₁]
      rw [stepAux_clockLiftStmt]; cases (TM2.stepAux (M.tm.m l') v S).l <;> rfl
    have hb₁ : ∀ k, (c₁.stk k).length ≤ b + M.tm.stepPushBound := fun k ↦
      (M.tm.length_step_stk_le hstep_sim k).trans (Nat.add_le_add_right (hb k) _)
    rcases hcl₁ : c₁.l with _ | l₁
    · rw [hcl₁] at hstep_lift
      have hev_eq : evalTM2Steps M.tm (t + 1) ⟨some l', v, S⟩ = some c₁ := by
        rw [evalTM2Steps_succ_some, hstep_sim, Option.bind_some]
        exact evalTM2Steps_of_none M.tm t c₁ hcl₁
      refine ⟨2, by omega, 3, t, c₁.stk, by omega, fun k ↦ (hb₁ k).trans (by
        rw [Nat.succ_mul]; omega), Or.inl ⟨rfl, c₁, hev_eq, rfl⟩, ?_⟩
      rw [iterateBindSomeStep _ 1 hclk, Function.iterate_one]; exact hstep_lift
    · rw [hcl₁] at hstep_lift
      rcases ih c₁.var l₁ c₁.stk (b + M.tm.stepPushBound) hb₁ with
        ⟨s, hs, lbl, t', S_fin, ht', hS, hcase, hev⟩
      rw [evalTM2Steps_succ_some, hstep_sim, Option.bind_some]
      have hsub : (⟨some l₁, c₁.var, c₁.stk⟩ : M.tm.Cfg) = c₁ :=
        cfgExt hcl₁.symm rfl fun _ ↦ rfl
      rw [hsub] at hcase
      refine ⟨s + 2, by omega, lbl, t', S_fin, by omega, fun k ↦ (hS k).trans (by
        rw [Nat.succ_mul]; omega), hcase, ?_⟩
      rw [iterateBindSomeStep _ (s + 1) hclk, iterateBindSomeStep _ s hstep_lift, hev]

private lemma clockProg_sim {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) [Fintype M.tm.K] [DecidableEq M.tm.K]
    (dα : αΓ) (dβ : βΓ) (eK : M.tm.K ≃ Fin (Fintype.card M.tm.K)) (t : ℕ) (c : M.tm.Cfg)
    (l : M.tm.Λ) (hcl : c.l = some l) (b : ℕ) (hb : ∀ k, (c.stk k).length ≤ b) :
    ∃ s ≤ 2 * t + 1, ∃ (lbl : Fin 6) (t' : ℕ) (S_fin : ∀ k, List (M.tm.Γ k)),
      t' ≤ t ∧ (∀ k, (S_fin k).length ≤ b + t * M.tm.stepPushBound) ∧
      ((lbl = 3 ∧ ∃ c_end, evalTM2Steps M.tm t c = some c_end ∧ c_end.stk = S_fin) ∨
        (lbl = 4 ∧ evalTM2Steps M.tm t c = none ∧ t' = 0)) ∧
      (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
        (some (clockCfg αΓ βΓ (some (.inr (.inl 2))) c.var l c.stk [] [] t [] [])) =
        some (clockCfg αΓ βΓ (some (.inr (.inl lbl))) M.tm.initialState M.tm.main
          S_fin [] [] t' [] []) := by
  rcases c with ⟨_ | l', v, S⟩
  · cases hcl
  · obtain rfl := Option.some.inj hcl
    exact clockProg_sim_aux M dα dβ eK t v l' S b hb

private lemma clockProg_finish {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) [Fintype M.tm.K] [DecidableEq M.tm.K]
    (dα : αΓ) (dβ : βΓ) (eK : M.tm.K ≃ Fin (Fintype.card M.tm.K))
    (S : ∀ k, List (M.tm.Γ k)) (t : ℕ) (u₃ : List βΓ) (B : ℕ) (hB : ∀ k, (S k).length ≤ B) :
    ∃ s ≤ t + Fintype.card M.tm.K * (B + 1) + u₃.length + 3,
      (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
        (some (clockCfg αΓ βΓ (some (.inr (.inl 4))) M.tm.initialState M.tm.main S [] [] t u₃ [])) =
        some (clockCfg αΓ βΓ none M.tm.initialState M.tm.main
          (fun _ ↦ []) [] [] 0 [] u₃.reverse) := by
  let N := Fintype.card M.tm.K
  let v₀ : Clockσ M.tm αΓ βΓ := (M.tm.initialState, M.tm.main, none, none, none, false)
  have hclk := eval_popDrainStmt (clockProg M dα dβ eK) (.inr 2 : M.tm.K ⊕ Fin 5)
    (fun s ↦ s.2.2.2.2.2) (fun b ↦ (M.tm.initialState, M.tm.main, none, none, none, b)) v₀ rfl rfl
    (.inr (.inl 4)) (drainLbl N 0) rfl
    (clockStk S ([] : List (αΓ ⊕ Unit)) [] 0 u₃ []) (List.replicate t ())
  rw [List.length_replicate] at hclk
  rw [show (⟨some (.inr (.inl 4)), v₀,
        Function.update (clockStk S ([] : List (αΓ ⊕ Unit)) [] 0 u₃ []) (.inr 2)
          (List.replicate t ())⟩ :
        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
      clockCfg αΓ βΓ (some (.inr (.inl 4))) M.tm.initialState M.tm.main S [] [] t u₃ []
    from cfgExt rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at hclk
  rw [show (⟨some (drainLbl N 0), v₀,
        Function.update (clockStk S ([] : List (αΓ ⊕ Unit)) [] 0 u₃ []) (.inr 2) []⟩ :
        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
      clockCfg αΓ βΓ (some (drainLbl N 0)) M.tm.initialState M.tm.main S [] [] 0 u₃ []
    from cfgExt rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at hclk
  have hdrainAll : ∀ (m i : ℕ) (_ : i + m = N) (S' : ∀ k, List (M.tm.Γ k)),
      (∀ k, (eK k).1 < i → S' k = []) → (∀ k, (S' k).length ≤ B) →
      ∃ s ≤ m * (B + 1), (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
        (some (clockCfg αΓ βΓ (some (drainLbl N i)) M.tm.initialState M.tm.main S' [] [] 0 u₃ [])) =
        some (clockCfg αΓ βΓ (some (.inr (.inl 5))) M.tm.initialState M.tm.main
          (fun _ ↦ []) [] [] 0 u₃ []) := fun m ↦ by
    induction m with
    | zero =>
      intro i hi S' hz _
      refine ⟨0, Nat.zero_le _, congrArg some (clockCfg_ext αΓ βΓ
        (by simp [drainLbl, show ¬ i < N by omega]) rfl rfl
        (fun k ↦ hz k (by have := (eK k).2; omega)) rfl rfl rfl rfl rfl)⟩
    | succ m ih =>
      intro i hi S' hz hSb; have hiN : i < N := by omega
      let ii : Fin N := ⟨i, hiN⟩
      have h1 := eval_popDrainStmt (clockProg M dα dβ eK) (.inl (eK.symm ii))
        (fun s ↦ s.2.2.2.2.2) (fun b ↦ (M.tm.initialState, M.tm.main, none, none, none, b))
        v₀ rfl rfl (.inr (.inr ii)) (drainLbl N (ii.1 + 1)) rfl
        (clockStk S' ([] : List (αΓ ⊕ Unit)) [] 0 u₃ []) (S' (eK.symm ii))
      rw [show (⟨some (.inr (.inr ii)), v₀,
            Function.update (clockStk S' ([] : List (αΓ ⊕ Unit)) [] 0 u₃ [])
              (.inl (eK.symm ii)) (S' (eK.symm ii))⟩ :
            TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
          clockCfg αΓ βΓ (some (drainLbl N i)) M.tm.initialState M.tm.main S' [] [] 0 u₃ []
        from cfgExt (by dsimp only [drainLbl]; rw [dite_eq_left hiN]; rfl) rfl fun
          | .inl k => by
            by_cases hki : k = eK.symm ii
            · subst hki; simp [clockCfg, clockStk]
            · simp [clockCfg, clockStk, Function.update_of_ne (fun h ↦ hki (Sum.inl.inj h))]
          | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at h1
      rw [show (⟨some (drainLbl N (ii.1 + 1)), v₀,
            Function.update (clockStk S' ([] : List (αΓ ⊕ Unit)) [] 0 u₃ [])
              (.inl (eK.symm ii)) []⟩ :
            TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
          clockCfg αΓ βΓ (some (drainLbl N (i + 1))) M.tm.initialState M.tm.main
            (Function.update S' (eK.symm ii) []) [] [] 0 u₃ []
        from cfgExt rfl rfl fun
          | .inl k => by
            by_cases hki : k = eK.symm ii
            · subst hki; simp [clockCfg, clockStk]
            · simp [clockCfg, clockStk, hki]
          | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at h1
      have hrec := ih (i + 1) (by omega) (Function.update S' (eK.symm ii) [])
        (fun k hk ↦ by
          by_cases hki : k = eK.symm ii
          · subst hki; simp
          · rw [Function.update_of_ne hki]
            exact hz k (by
              have hne : eK k ≠ ii := fun h ↦ hki (eK.symm_apply_eq.mpr h.symm).symm
              have : (eK k).1 ≠ i := fun h ↦ hne (Fin.ext h)
              omega))
        (fun k ↦ by
          by_cases hki : k = eK.symm ii
          · subst hki; simp
          · rw [Function.update_of_ne hki]; exact hSb k)
      rcases existsIterateTrans h1 hrec with ⟨s, hs, hev⟩
      have hlen := hSb (eK.symm ii); rw [Nat.succ_mul]; exact ⟨s, by omega, hev⟩
  have h5 := eval_revTransferStmt (clockProg M dα dβ eK)
    (.inr 3 : M.tm.K ⊕ Fin 5) (.inr 4 : M.tm.K ⊕ Fin 5) (by simp) id
    (fun s ↦ s.2.2.2.2.1) (fun o ↦ (M.tm.initialState, M.tm.main, none, none, o, false))
    v₀ (fun _ ↦ rfl) rfl dβ (.inr (.inl 5)) none rfl
    (clockStk (fun _ ↦ []) ([] : List (αΓ ⊕ Unit)) [] 0 ([] : List βΓ) []) u₃ []
  rw [List.map_id, List.append_nil] at h5
  rw [show (⟨some (.inr (.inl 5)), v₀,
        Function.update (Function.update (clockStk (fun _ ↦ []) ([] : List (αΓ ⊕ Unit)) [] 0
          ([] : List βΓ) []) (.inr 3) u₃) (.inr 4) []⟩ :
        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
      clockCfg αΓ βΓ (some (.inr (.inl 5))) M.tm.initialState M.tm.main (fun _ ↦ []) [] [] 0 u₃ []
    from cfgExt rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at h5
  rw [show (⟨none, v₀, Function.update (Function.update (clockStk (fun _ ↦ [])
        ([] : List (αΓ ⊕ Unit)) [] 0 ([] : List βΓ) []) (.inr 3) []) (.inr 4) u₃.reverse⟩ :
        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
      clockCfg αΓ βΓ none M.tm.initialState M.tm.main (fun _ ↦ []) [] [] 0 [] u₃.reverse
    from cfgExt rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at h5
  rcases existsIterateTrans (existsIterateTrans hclk
    (hdrainAll N 0 (Nat.zero_add N) S (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hB)) h5 with
    ⟨s, hs, hev⟩
  exact ⟨s, by dsimp only [N] at hs; omega, hev⟩

private lemma evalsTo_halted_eq {σ : Type*} {f : σ → Option σ} (hl : σ → Bool)
    (hnone : ∀ c, hl c = true → f c = none) {s₁ s₂ : ℕ} {c d₁ d₂ : σ}
    (h1 : (flip bind f)^[s₁] (some c) = some d₁) (hd1 : hl d₁ = true)
    (h2 : (flip bind f)^[s₂] (some c) = some d₂) (hd2 : hl d₂ = true) : d₁ = d₂ := by
  induction s₁ generalizing s₂ c with
  | zero =>
    obtain rfl : c = d₁ := Option.some.inj h1
    cases s₂ with
    | zero => exact Option.some.inj h2
    | succ s₂ =>
      rw [Function.iterate_succ_apply] at h2; change (flip bind f)^[s₂] (f c) = some d₂ at h2
      rw [hnone c hd1, iterateBindNone] at h2; cases h2
  | succ s₁ ih =>
    rcases hfc : f c with _ | c'
    · rw [Function.iterate_succ_apply] at h1; change (flip bind f)^[s₁] (f c) = some d₁ at h1
      rw [hfc, iterateBindNone] at h1; cases h1
    · cases s₂ with
      | zero => obtain rfl : c = d₂ := Option.some.inj h2; rw [hnone c hd2] at hfc; cases hfc
      | succ s₂ =>
        rw [iterateBindSomeStep f s₁ hfc] at h1; rw [iterateBindSomeStep f s₂ hfc] at h2
        exact ih h1 h2

end ClockedTM2

/-- Every polynomial-time machine `ComputableInPolyTime ea eb f` admits a total polynomial-time
raw list function `fRaw : List αΓ → List βΓ` agreeing with `eb (f a)` on all valid codewords
`ea a`. -/
theorem exists_raw_of_computableInPolyTime {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ fRaw : List αΓ → List βΓ,
      ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) fRaw ∧
      ∀ a : α, fRaw (ea a) = eb (f a) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  by_cases hα : Nonempty αΓ
  · by_cases hβ : Nonempty βΓ
    · obtain ⟨dα⟩ := hα; obtain ⟨dβ⟩ := hβ
      rcases computableInPolyTime_iff.mp hf with ⟨M⟩
      let _ := M.tm.kDecidableEq; let _ := M.tm.kFin; let _ := M.tm.ΛFin
      let _ := M.tm.σFin; let _ := M.tm.Γk₀Fin
      let eK := Fintype.equivFin M.tm.K; let N := Fintype.card M.tm.K
      let rawPair : List αΓ × ℕ → List βΓ := fun p ↦
        (evalTM2Steps M.tm p.2 (initList M.tm (p.1.map M.inputAlphabet.invFun))).elim []
          fun c ↦ (c.stk M.tm.k₁).map M.outputAlphabet
      let B := M.tm.stepPushBound
      let pTime : Polynomial ℕ :=
        Polynomial.C ((N + 2) * B + N + 8) * Polynomial.X + Polynomial.C (N + 7)
      let Mpair : TM2ComputableInPolyTime (encodeProdList (id : List αΓ → List αΓ) unaryUnit)
          (id : List βΓ → List βΓ) rawPair :=
        { tm := { K := M.tm.K ⊕ Fin 5, k₀ := .inr 0, k₁ := .inr 4, Γ := clockΓ M.tm αΓ βΓ,
                    Λ := ClockΛ M.tm N, main := .inr (.inl 0), σ := Clockσ M.tm αΓ βΓ,
                    initialState := (M.tm.initialState, M.tm.main, none, none, none, false),
                    Γk₀Fin := inferInstanceAs (Fintype (αΓ ⊕ Unit)), m := clockProg M dα dβ eK }
          inputAlphabet := Equiv.refl (αΓ ⊕ Unit), outputAlphabet := Equiv.refl βΓ, time := pTime
          outputsFun := fun ⟨L, t⟩ ↦ by
            let inL := L.map M.inputAlphabet.invFun; let c₀ := initList M.tm inL
            let W : List (αΓ ⊕ Unit) := encodeProdList (id : List αΓ → List αΓ) unaryUnit (L, t)
            have hev_all : ∃ s ≤ pTime.eval W.length,
                (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
                  (some (clockCfg αΓ βΓ (some (.inr (.inl 0))) M.tm.initialState M.tm.main
                    (fun _ ↦ []) W [] 0 [] [])) =
                  some (clockCfg αΓ βΓ none M.tm.initialState M.tm.main
                    (fun _ ↦ []) [] [] 0 [] (rawPair (L, t))) := by
              have h01 := clockProg_phase01 M dα dβ eK L t
              have hc₀_b : ∀ k, (c₀.stk k).length ≤ L.length := fun k ↦ by
                by_cases hk : k = M.tm.k₀ <;> [subst hk; skip] <;> simp [c₀, initList, inL, *]
              rcases clockProg_sim M dα dβ eK t c₀ M.tm.main rfl L.length hc₀_b with
                ⟨w_sim, hw_sim, _, t', S_fin, ht', hS, hcase, hev_sim⟩
              have hpost : ∃ s ≤ 2 * t + t' + N * (L.length + t * B + 1) +
                  2 * (L.length + t * B) + 5, (flip bind (TM2.step (clockProg M dα dβ eK)))^[s]
                    (some (clockCfg αΓ βΓ (some (.inr (.inl 2))) c₀.var M.tm.main
                      c₀.stk [] [] t [] [])) =
                    some (clockCfg αΓ βΓ none M.tm.initialState M.tm.main
                      (fun _ ↦ []) [] [] 0 [] (rawPair (L, t))) := by
                let v₀ : Clockσ M.tm αΓ βΓ :=
                  (M.tm.initialState, M.tm.main, none, none, none, false)
                rcases hcase with ⟨rfl, c_end, heval, rfl⟩ | ⟨rfl, heval, rfl⟩
                · have hraw : rawPair (L, t) = (c_end.stk M.tm.k₁).map M.outputAlphabet := by
                    dsimp only [rawPair]; change (evalTM2Steps M.tm t c₀).elim [] _ = _
                    rw [heval]; rfl
                  have hemit := eval_revTransferStmt (clockProg M dα dβ eK)
                    (.inl M.tm.k₁ : M.tm.K ⊕ Fin 5) (.inr 3 : M.tm.K ⊕ Fin 5)
                    (by simp) M.outputAlphabet (fun s ↦ s.2.2.2.2.1)
                    (fun o ↦ (M.tm.initialState, M.tm.main, none, none, o, false)) v₀
                    (fun _ ↦ rfl) rfl dβ (.inr (.inl 3)) (some (.inr (.inl 4))) rfl
                    (clockStk c_end.stk ([] : List (αΓ ⊕ Unit)) [] t' ([] : List βΓ) [])
                    (c_end.stk M.tm.k₁) []
                  rw [List.append_nil] at hemit
                  rw [show (⟨some (.inr (.inl 3)), v₀,
                        Function.update (Function.update (clockStk c_end.stk
                          ([] : List (αΓ ⊕ Unit)) [] t' ([] : List βΓ) [])
                          (.inl M.tm.k₁) (c_end.stk M.tm.k₁)) (.inr 3) []⟩ :
                        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
                      clockCfg αΓ βΓ (some (.inr (.inl 3))) M.tm.initialState M.tm.main
                        c_end.stk [] [] t' [] []
                    from cfgExt rfl rfl fun
                      | .inl k => by
                        by_cases hk : k = M.tm.k₁
                        · subst hk; simp [clockCfg, clockStk]
                        · simp [clockCfg, clockStk,
                            Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
                      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at hemit
                  rw [show (⟨some (.inr (.inl 4)), v₀,
                        Function.update (Function.update (clockStk c_end.stk
                          ([] : List (αΓ ⊕ Unit)) [] t' ([] : List βΓ) [])
                          (.inl M.tm.k₁) []) (.inr 3)
                          ((c_end.stk M.tm.k₁).reverse.map M.outputAlphabet)⟩ :
                        TM2.Cfg (clockΓ M.tm αΓ βΓ) (ClockΛ M.tm N) (Clockσ M.tm αΓ βΓ)) =
                      clockCfg αΓ βΓ (some (.inr (.inl 4))) M.tm.initialState M.tm.main
                        (Function.update c_end.stk M.tm.k₁ []) [] [] t'
                        ((c_end.stk M.tm.k₁).reverse.map M.outputAlphabet) []
                    from cfgExt rfl rfl fun
                      | .inl k => by
                        by_cases hk : k = M.tm.k₁
                        · subst hk; simp [clockCfg, clockStk]
                        · simp [clockCfg, clockStk, hk]
                      | .inr j => by fin_cases j <;> simp [clockCfg, clockStk]] at hemit
                  have hclean := clockProg_finish M dα dβ eK (Function.update c_end.stk M.tm.k₁ [])
                    t' ((c_end.stk M.tm.k₁).reverse.map M.outputAlphabet) (L.length + t * B)
                    fun k ↦ by
                      by_cases hk : k = M.tm.k₁
                      · subst hk; simp
                      · rw [Function.update_of_ne hk]; exact hS k
                  rw [← List.map_reverse, List.reverse_reverse, ← hraw] at hclean
                  have hg_le : (c_end.stk M.tm.k₁).length ≤ L.length + t * M.tm.stepPushBound :=
                    hS M.tm.k₁
                  have hlen_rev : ((c_end.stk M.tm.k₁).reverse.map M.outputAlphabet).length ≤
                      L.length + t * M.tm.stepPushBound := by
                    simpa only [List.length_map, List.length_reverse] using hg_le
                  rcases existsIterateTrans (existsIterateTrans ⟨w_sim, hw_sim, hev_sim⟩ hemit)
                    hclean with ⟨s, hs, h⟩
                  dsimp only [N, B] at hclean hs ⊢
                  exact ⟨s, by omega, h⟩
                · have hraw : rawPair (L, t) = [] := by
                    dsimp only [rawPair]; change (evalTM2Steps M.tm t c₀).elim [] _ = _
                    rw [heval]; rfl
                  have hclean := clockProg_finish M dα dβ eK S_fin 0 [] (L.length + t * B) hS
                  rw [List.reverse_nil] at hclean
                  rw [hraw]
                  rcases existsIterateTrans ⟨w_sim, hw_sim, hev_sim⟩ hclean with ⟨s, hs, h⟩
                  dsimp only [N, B] at hclean hs ⊢
                  simp only [List.length_nil] at hs
                  exact ⟨s, by omega, h⟩
              rcases existsIterateTrans h01 hpost with ⟨s, hs, h⟩
              have hWlen : W.length = L.length + t := by simp [W, unaryUnit_def]
              simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, hWlen]
              dsimp only [N, B] at hs ⊢
              have hexp : ((Fintype.card M.tm.K + 2) * M.tm.stepPushBound +
                  Fintype.card M.tm.K + 8) * (L.length + t) =
                  (Fintype.card M.tm.K + 2) * M.tm.stepPushBound * (L.length + t) +
                  Fintype.card M.tm.K * (L.length + t) + 8 * (L.length + t) := by ring
              have h2 : 2 * (t * M.tm.stepPushBound) +
                  Fintype.card M.tm.K * (t * M.tm.stepPushBound) ≤
                  (Fintype.card M.tm.K + 2) * M.tm.stepPushBound * (L.length + t) := by
                rw [show (Fintype.card M.tm.K + 2) * M.tm.stepPushBound * (L.length + t) =
                  (Fintype.card M.tm.K + 2) * M.tm.stepPushBound * L.length +
                  (2 * (t * M.tm.stepPushBound) +
                    Fintype.card M.tm.K * (t * M.tm.stepPushBound)) by ring]
                exact Nat.le_add_left _ _
              have h1 : Fintype.card M.tm.K * (L.length + t * M.tm.stepPushBound + 1) =
                  Fintype.card M.tm.K * L.length +
                  Fintype.card M.tm.K * (t * M.tm.stepPushBound) + Fintype.card M.tm.K := by ring
              have h3 : Fintype.card M.tm.K * L.length ≤
                  Fintype.card M.tm.K * (L.length + t) :=
                Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
              exact ⟨s, by linarith, h⟩
            have hmi : W.map (Equiv.refl (αΓ ⊕ Unit)).invFun = W := List.map_id W
            have hmo : (rawPair (L, t)).map (Equiv.refl βΓ).invFun = rawPair (L, t) := List.map_id _
            dsimp only [id_eq]; rw [hmi, hmo]
            exact @outputsInTimeOfExists (M.tm.K ⊕ Fin 5) _ _ (.inr 0) (.inr 4) (clockΓ M.tm αΓ βΓ)
              (inferInstanceAs (Fintype (αΓ ⊕ Unit))) (ClockΛ M.tm N) _ (.inr (.inl 0))
              (Clockσ M.tm αΓ βΓ) _ (M.tm.initialState, M.tm.main, none, none, none, false)
              (clockProg M dα dβ eK) W (rawPair (L, t)) (pTime.eval W.length) _ _
              ⟨rfl, rfl, rfl, fun k hk ↦ by
                rcases k with _ | j; · rfl
                · fin_cases j <;> first | exact (hk rfl).elim | rfl⟩
              ⟨rfl, rfl, rfl, fun k hk ↦ by
                rcases k with _ | j; · rfl
                · fin_cases j <;> first | exact (hk rfl).elim | rfl⟩
              hev_all }
      let fRaw : List αΓ → List βΓ := fun L ↦ rawPair (L, M.time.eval L.length)
      refine ⟨fRaw, ((computableInPolyTime_id id).prodMk
        (computableInPolyTime_evalPoly_unary id M.time)).comp
        (computableInPolyTime_iff.mpr ⟨Mpair⟩), fun a ↦ ?_⟩
      have hout := M.outputsFun a
      have heval := evalTM2Steps_of_evals hout.evals_in_steps (by simp [haltList]) hout.steps_le_m
      have hstk : ((haltList M.tm ((eb (f a)).map M.outputAlphabet.invFun) :
          TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ).stk M.tm.k₁) =
          (eb (f a)).map M.outputAlphabet.invFun := by simp [haltList]
      dsimp only [fRaw, rawPair]; rw [heval, Option.elim_some, hstk, List.map_map]; simp
    · have hempty : ∀ L : List βΓ, L = [] := fun L ↦ by
        cases L with | nil => rfl | cons x _ => exact (hβ ⟨x⟩).elim
      exact ⟨fun _ ↦ [], pconst [], fun a ↦ (hempty _).symm⟩
  · have hempty : ∀ L : List αΓ, L = [] := fun L ↦ by
      cases L with | nil => rfl | cons x _ => exact (hα ⟨x⟩).elim
    by_cases ha : Nonempty α
    · obtain ⟨a₀⟩ := ha
      exact ⟨fun _ ↦ eb (f a₀), pconst (eb (f a₀)), fun a ↦ by
        have hea : ea a = ea a₀ := (hempty (ea a)).trans (hempty (ea a₀)).symm
        rcases computableInPolyTime_iff.mp hf with ⟨M⟩; let _ := M.tm.kDecidableEq
        have h0 : (flip bind M.tm.step)^[(M.outputsFun a).steps]
            (some (initList M.tm ((ea a).map M.inputAlphabet.invFun))) =
            Option.map (haltList M.tm) (some ((eb (f a)).map M.outputAlphabet.invFun)) :=
          (M.outputsFun a).evals_in_steps
        have h1 : (flip bind M.tm.step)^[(M.outputsFun a₀).steps]
            (some (initList M.tm ((ea a₀).map M.inputAlphabet.invFun))) =
            Option.map (haltList M.tm) (some ((eb (f a₀)).map M.outputAlphabet.invFun)) :=
          (M.outputsFun a₀).evals_in_steps
        have hinit_eq : initList M.tm ((ea a).map M.inputAlphabet.invFun) =
            initList M.tm ((ea a₀).map M.inputAlphabet.invFun) := by rw [hea]
        have h0' : (flip bind M.tm.step)^[(M.outputsFun a).steps]
            (some (initList M.tm ((ea a₀).map M.inputAlphabet.invFun))) =
            Option.map (haltList M.tm) (some ((eb (f a)).map M.outputAlphabet.invFun)) := by
          rw [← hinit_eq]; exact h0
        have heq := evalsTo_halted_eq (fun c : M.tm.Cfg ↦ c.l.isNone)
          (fun c hc ↦ by rcases c with ⟨_ | _, _, _⟩ <;> [rfl; cases hc])
          h0' (by simp [haltList]) h1 (by simp [haltList])
        have hstk := congrArg (fun c : M.tm.Cfg ↦ c.stk M.tm.k₁) heq
        simp only [haltList, dite_true] at hstk
        exact (List.map_injective_iff.mpr M.outputAlphabet.symm.injective hstk).symm⟩
    · exact ⟨fun _ ↦ [], pconst [], fun a ↦ (ha ⟨a⟩).elim⟩

/-- Bit-serialized version of `exists_raw_of_computableInPolyTime`: produces a total
`List Bool → List Bool` polynomial-time map matching `encodeListToBits (eb (f a))` on all
`encodeListToBits (ea a)`. -/
theorem exists_rawBits_of_computableInPolyTime {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ fRaw : List Bool → List Bool,
      ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) fRaw ∧
      ∀ a : α, fRaw (encodeListToBits (ea a)) = encodeListToBits (eb (f a)) := by
  obtain ⟨fRawΓ, hfRawΓ, hEq⟩ := exists_raw_of_computableInPolyTime hf
  refine ⟨fun bs ↦ encodeListToBits (fRawΓ (decodeListFromBits αΓ bs)),
    ((computableInPolyTime_decodeListFromBits αΓ).comp hfRawΓ).comp
      computableInPolyTime_encodeListToBits, fun a ↦ ?_⟩
  dsimp only; rw [decodeListFromBits_encodeListToBits, hEq]

end Papers.arxiv_2407_02515
