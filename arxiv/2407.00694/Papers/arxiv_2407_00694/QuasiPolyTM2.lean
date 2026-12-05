module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2407_00694.TransHypPrimitives
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Pointwise `FinTM2` Runtime Combinators, Unary Exponentiation, and Quasi-Polynomial Preparation

This module provides subtype lifting for `ComputableInPolyTime`, polynomial-time unary binary
logarithm `Nat.log 2`, pointwise step-bounded composition and Cartesian pairing for
`Turing.TM2ComputableAux`, an explicit unary exponentiation machine `powUnaryAuxTM`, and the
argument-preparation machine `M_prep` for the quasi-polynomial bound of Algorithm 1 in Arnaud
Mary, *Enumeration of minimal transversals of hypergraphs of bounded VC-dimension*
(`arXiv:2407.00694`, 2026-01-30 revision).

## Main declarations

- `Papers.arxiv_2407_00694.computableInPolyTime_subtype_lift`: subtype lifting of
  `ComputableInPolyTime`.
- `Papers.arxiv_2407_00694.computableInPolyTime_log2_unary`: polynomial-time unary `Nat.log 2`.
- `Papers.arxiv_2407_00694.tm2CompOutputsInTime`,
  `Papers.arxiv_2407_00694.computableInTime_comp`,
  `Papers.arxiv_2407_00694.tm2ProdMkOutputsInTime`: pointwise runtime composition and pairing.
- `Papers.arxiv_2407_00694.powUnaryAuxTM`,
  `Papers.arxiv_2407_00694.powUnaryAuxTM_outputsInTime`,
  `Papers.arxiv_2407_00694.powUnary_computableInTime_pointwise`: explicit unary exponentiation.
- `Papers.arxiv_2407_00694.quasiPolyK`, `Papers.arxiv_2407_00694.quasiPolyB`,
  `Papers.arxiv_2407_00694.quasiPolyArgs`, `Papers.arxiv_2407_00694.M_prep`,
  `Papers.arxiv_2407_00694.M_prep_outputsInTime`,
  `Papers.arxiv_2407_00694.length_encode_quasiPolyArgs_le`,
  `Papers.arxiv_2407_00694.computableInTime_quasiPolyArgs`: quasi-polynomial solver
  argument preparation and time bounds.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):
- Section 3.3 (Quasi-polynomial corollary): `quasiPolyK`, `quasiPolyB`, `quasiPolyArgs`,
  `M_prep`, `M_prep_outputsInTime`, `computableInTime_quasiPolyArgs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability Turing StateTransition

/-! ### Subtype Lifting and Polynomial-Time Unary Binary Logarithm -/

/-- Lifting a polynomial-time computable function `f : α → β` along a subtype implication
`∀ a, P a → Q (f a)` preserves polynomial-time computability. -/
theorem computableInPolyTime_subtype_lift {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {P : α → Prop} {Q : β → Prop} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) (hPQ : ∀ a, P a → Q (f a)) :
    ComputableInPolyTime (fun x : Subtype P ↦ ea x.1) (fun y : Subtype Q ↦ eb y.1)
      (fun x ↦ ⟨f x.1, hPQ x.1 x.2⟩) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
       time := M.time
       outputsFun := fun x ↦ M.outputsFun x.1 }⟩

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Binary floor logarithm `Nat.log 2` in unary encoding is computable in polynomial time. -/
theorem computableInPolyTime_log2_unary :
    ComputableInPolyTime unaryUnit unaryUnit (Nat.log 2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  have h2 : ComputableInPolyTime enc unaryUnit (fun _ : ℕ × ℕ ↦ 2) :=
    computableInPolyTime_const enc unaryUnit 2
  have hn : ComputableInPolyTime enc unaryUnit Prod.fst :=
    computableInPolyTime_fst unaryUnit unaryUnit
  have hi1 : ComputableInPolyTime enc unaryUnit (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    (computableInPolyTime_snd unaryUnit unaryUnit).comp computableInPolyTime_succ_unary
  have hpow : ComputableInPolyTime enc unaryUnit (fun q : ℕ × ℕ ↦ powCap 2 (q.2 + 1) q.1) :=
    ((h2.prodMk hn).prodMk hi1).comp computableInPolyTime_powCap
  have hP : ComputableInPolyTime enc encodeBool
      (fun q : ℕ × ℕ ↦ decide (powCap 2 (q.2 + 1) q.1 ≤ q.1)) :=
    (hpow.prodMk hn).comp computableInPolyTime_le_unary
  refine ((computableInPolyTime_id unaryUnit).count_lt hP).of_eq fun n ↦ ?_
  dsimp only [id_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · have hpred :
        (fun i ↦ decide (powCap 2 (i + 1) n ≤ n)) = (fun i ↦ decide (i < Nat.log 2 n)) := by
      funext i; simp only [powCap_eq_min_pow, min_le_iff, decide_eq_decide]
      rw [← Nat.le_log_iff_pow_le (by omega) hn0.ne']; omega
    rw [hpred]
    exact count_range_lt_eq n (Nat.log 2 n) (Nat.log_le_self 2 n)

/-! ### Private `FinTM2` Splicing Primitives -/

section TM2Primitives

private noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

private lemma exists_iterate_step_of {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) (hstep : f c = some c') :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d :=
  exists_iterate_step hstep h

private lemma update_inj_eq {K K' : Type} [DecidableEq K] [DecidableEq K'] {Γ' : K' → Type}
    (inj : K → K') (hinj : Function.Injective inj)
    (mkStk : (∀ k, List (Γ' (inj k))) → ∀ k', List (Γ' k'))
    (hget : ∀ S k, mkStk S (inj k) = S k)
    (hother : ∀ S S' k', (∀ k, k' ≠ inj k) → mkStk S k' = mkStk S' k')
    (S : ∀ k, List (Γ' (inj k))) (k : K) (u : List (Γ' (inj k))) :
    Function.update (mkStk S) (inj k) u = mkStk (Function.update S k u) := by
  funext k'
  by_cases h : ∃ j, k' = inj j
  · rcases h with ⟨j, rfl⟩; rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self, hget, Function.update_self]
    · rw [Function.update_of_ne (fun e ↦ hj (hinj e)), hget, hget, Function.update_of_ne hj]
  · have h' : ∀ j, k' ≠ inj j := fun j hj ↦ h ⟨j, hj⟩
    rw [Function.update_of_ne (h' k), hother S (Function.update S k u) k' h']

private lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

private def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

private lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

private def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀)
          (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

private lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk; rw [Function.update_self, Function.update_self, hstk_eq _ acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq _ acc k,
          Function.update_of_ne hk]; rfl

end TM2Primitives

/-! ### Pointwise `FinTM2` Runtime Composition and Cartesian Pairing -/

private abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit
private abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

private abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

private noncomputable def compAuxProg {αΓ βΓ γΓ : Type}
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux βΓ γΓ) :
    CompΛ M₁.tm.Λ M₂.tm.Λ →
      TM2.Stmt (compΓ M₁.tm.Γ M₂.tm.Γ βΓ) (CompΛ M₁.tm.Λ M₂.tm.Λ)
        (M₁.tm.σ × M₂.tm.σ × Option βΓ × Option (M₂.tm.Γ M₂.tm.k₀)) :=
  let v₀ := (M₁.tm.initialState, M₂.tm.initialState, none, none)
  fun
  | .inl (.inl l) => liftStmt (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (M₁.tm.m l)
  | .inr false => transferStmt (.inl (.inl M₁.tm.k₁)) (.inr ()) M₁.outputAlphabet
      (fun s ↦ s.2.2.1) (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, o, none)) v₀
      (.inr false) (some (.inr true)) (sampleOpt βΓ)
  | .inr true => transferStmt (.inr ()) (.inl (.inr M₂.tm.k₀)) M₂.inputAlphabet.symm
      (fun s ↦ s.2.2.2) (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, none, o)) v₀
      (.inr true) (some (.inl (.inr M₂.tm.main))) (sampleOpt (M₂.tm.Γ M₂.tm.k₀))
  | .inl (.inr l) => liftStmt (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr) none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (M₂.tm.m l)

private noncomputable def compAuxTM {αΓ βΓ γΓ : Type} [Fintype βΓ]
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux βΓ γΓ) :
    Turing.TM2ComputableAux αΓ γΓ :=
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq
  let _ := M₁.tm.kFin; let _ := M₂.tm.kFin; let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin
  let _ := M₁.tm.σFin; let _ := M₂.tm.σFin; let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin
  { tm := { K := CompK M₁.tm.K M₂.tm.K, k₀ := .inl (.inl M₁.tm.k₀), k₁ := .inl (.inr M₂.tm.k₁),
              Γ := compΓ M₁.tm.Γ M₂.tm.Γ βΓ, Λ := CompΛ M₁.tm.Λ M₂.tm.Λ,
              main := .inl (.inl M₁.tm.main),
              σ := M₁.tm.σ × M₂.tm.σ × Option βΓ × Option (M₂.tm.Γ M₂.tm.k₀),
              initialState := (M₁.tm.initialState, M₂.tm.initialState, none, none),
              Γk₀Fin := M₁.tm.Γk₀Fin, m := compAuxProg M₁ M₂ }
    inputAlphabet := M₁.inputAlphabet, outputAlphabet := M₂.outputAlphabet }

private noncomputable def compAuxTM_outputsInTime {αΓ βΓ γΓ : Type} [Fintype βΓ]
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux βΓ γΓ)
    {L₁ : List αΓ} {L₂ : List βΓ} {L₃ : List γΓ} {s₁ s₂ : ℕ}
    (h₁ : Turing.TM2OutputsInTime M₁.tm (L₁.map M₁.inputAlphabet.invFun)
      (some (L₂.map M₁.outputAlphabet.invFun)) s₁)
    (h₂ : Turing.TM2OutputsInTime M₂.tm (L₂.map M₂.inputAlphabet.invFun)
      (some (L₃.map M₂.outputAlphabet.invFun)) s₂) :
    Turing.TM2OutputsInTime (compAuxTM M₁ M₂).tm
      (L₁.map (compAuxTM M₁ M₂).inputAlphabet.invFun)
      (some (L₃.map (compAuxTM M₁ M₂).outputAlphabet.invFun))
      (s₁ + 2 * L₂.length + 2 + s₂) := by
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq
  let _ := M₁.tm.kFin; let _ := M₂.tm.kFin; let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin
  let _ := M₁.tm.σFin; let _ := M₂.tm.σFin; let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin
  let K' := CompK M₁.tm.K M₂.tm.K; let Γ' := compΓ M₁.tm.Γ M₂.tm.Γ βΓ
  let Λ' := CompΛ M₁.tm.Λ M₂.tm.Λ
  let σ' := M₁.tm.σ × M₂.tm.σ × Option βΓ × Option (M₂.tm.Γ M₂.tm.k₀)
  let v₀ : σ' := (M₁.tm.initialState, M₂.tm.initialState, none, none)
  let injK₁ : M₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : M₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : M₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl; let injΛ₂ : M₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog := compAuxProg M₁ M₂
  let in₁ := L₁.map M₁.inputAlphabet.invFun; let out₁ := L₂.map M₁.outputAlphabet.invFun
  let in₂ := L₂.map M₂.inputAlphabet.invFun; let out₃ := L₃.map M₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (M₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | _ => []
  let mkStk₂ : (∀ k, List (M₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | _ => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg M₁.tm.Γ M₁.tm.Λ M₁.tm.σ := initList M₁.tm in₁
  let halt₁ : TM2.Cfg M₁.tm.Γ M₁.tm.Λ M₁.tm.σ := haltList M₁.tm out₁
  let init₂ : TM2.Cfg M₂.tm.Γ M₂.tm.Λ M₂.tm.σ := initList M₂.tm in₂
  let halt₂ : TM2.Cfg M₂.tm.Γ M₂.tm.Λ M₂.tm.σ := haltList M₂.tm out₃
  have hinj₁ : Function.Injective injK₁ := Sum.inl_injective.comp Sum.inl_injective
  have hinj₂ : Function.Injective injK₂ := Sum.inl_injective.comp Sum.inr_injective
  have hp₁ : ∃ s ≤ s₁, (flip bind (TM2.step prog))^[s]
      (some (liftCfg injK₁ injΛ₁ (some (.inr false))
        (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ init₁)) =
      some (liftCfg injK₁ injΛ₁ (some (.inr false))
        (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨h₁.steps, h₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, M₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (update_inj_eq (Γ' := Γ') injK₁ hinj₁ mkStk₁ (fun _ _ ↦ rfl) fun
        | _, _, .inl (.inl j), h => (h j rfl).elim
        | _, _, .inl (.inr _), _ | _, _, .inr (), _ => rfl)
      (M₁.tm.m : M₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) M₁.tm.Λ M₁.tm.σ) prog (fun _ ↦ rfl)
      h₁.steps (by exact h₁.evals_in_steps)⟩
  rw [show liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ M₁.tm.k₁) out₁) (.inr ()) []⟩
    from cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk, injK₁, Function.comp_apply]
        rw [Function.update_of_ne (by simp)]
        by_cases hk : k = M₁.tm.k₁
        · subst hk; simp
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
            dite_eq_right hk]
      | .inl (.inr _) | .inr () => rfl] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ M₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    M₁.outputAlphabet (fun s ↦ s.2.2.1)
    (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ M₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  rw [show out₁.reverse.map M₁.outputAlphabet ++ [] = L₂.reverse by
    simp [out₁, ← List.map_reverse]] at hp_rev₁
  rw [show Function.update (Function.update emptyStk (injK₁ M₁.tm.k₁) []) (.inr ()) L₂.reverse =
      Function.update (Function.update emptyStk (.inr ()) L₂.reverse) (injK₂ M₂.tm.k₀) []
    from funext fun
      | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₁ <;> [subst hk; skip] <;>
          simp [emptyStk, injK₁, injK₂, *]
      | .inl (.inr k) => by by_cases hk : k = M₂.tm.k₀ <;> [subst hk; skip] <;>
          simp [emptyStk, injK₁, injK₂, *]
      | .inr () => by simp [injK₂]] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ M₂.tm.k₀) (fun h ↦ nomatch h)
    M₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ M₂.tm.main)) (sampleOpt (M₂.tm.Γ M₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (L₂.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ M₂.tm.k₀)))
  rw [show L₂.reverse.reverse.map M₂.inputAlphabet.symm ++ [] = in₂ by simp [in₂]] at hp_rev₂
  rw [show (⟨some (injΛ₂ M₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ M₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ init₂
    from cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk, injK₂, Function.comp_apply]
        by_cases hk : k = M₂.tm.k₀
        · subst hk; simp
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (by simp), dite_eq_right hk]]
    at hp_rev₂
  have hp₂ : ∃ s ≤ s₂, (flip bind (TM2.step prog))^[s]
      (some (liftCfg injK₂ injΛ₂ none
        (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
      some (liftCfg injK₂ injΛ₂ none
        (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨h₂.steps, h₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (M₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (update_inj_eq (Γ' := Γ') injK₂ hinj₂ mkStk₂ (fun _ _ ↦ rfl) fun
        | _, _, .inl (.inl _), _ | _, _, .inr (), _ => rfl
        | _, _, .inl (.inr j), h => (h j rfl).elim)
      (M₂.tm.m : M₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) M₂.tm.Λ M₂.tm.σ) prog (fun _ ↦ rfl)
      h₂.steps (by exact h₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ s₁ + 2 * L₂.length + 2 + s₂, (flip bind (TM2.step prog))^[s]
      (some (liftCfg injK₁ injΛ₁ (some (.inr false))
        (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ init₁)) =
      some (liftCfg injK₂ injΛ₂ none
        (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hout₁_len : out₁.length = L₂.length := by simp [out₁]
    have hmrev_len : L₂.reverse.length = L₂.length := List.length_reverse
    exact ⟨s, hs.trans (by omega), hev⟩
  dsimp only [compAuxTM]
  exact @outputsInTimeOfExists K' _ _ (injK₁ M₁.tm.k₀) (injK₂ M₂.tm.k₁) Γ' M₁.tm.Γk₀Fin Λ' _
    (injΛ₁ M₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ M₁.tm.k₀)))
    (out₃ : List (Γ' (injK₂ M₂.tm.k₁))) (s₁ + 2 * L₂.length + 2 + s₂)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ by
      rcases j with ((k | _) | ⟨⟩) <;> [simp [liftCfg, mkStk₁, init₁, initList,
        show k ≠ M₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]; rfl; rfl]⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ by
      rcases j with ((_ | k) | ⟨⟩) <;> [rfl; simp [liftCfg, mkStk₂, halt₂, haltList,
        show k ≠ M₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]; rfl]⟩
    hev_final

/-- Pointwise runtime composition for multi-stack Turing machines: given `M₁` and `M₂`, there
exists a composed machine running in `s₁ + 2 * L₂.length + 2 + s₂` steps whenever `M₁` maps
`L₁` to `L₂` in `s₁` steps and `M₂` maps `L₂` to `L₃` in `s₂` steps. -/
theorem tm2CompOutputsInTime {αΓ βΓ γΓ : Type}
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux βΓ γΓ) :
    ∃ M : Turing.TM2ComputableAux αΓ γΓ,
      ∀ (L₁ : List αΓ) (L₂ : List βΓ) (L₃ : List γΓ) (s₁ s₂ : ℕ),
        Nonempty (Turing.TM2OutputsInTime M₁.tm (L₁.map M₁.inputAlphabet.invFun)
          (some (L₂.map M₁.outputAlphabet.invFun)) s₁) →
        Nonempty (Turing.TM2OutputsInTime M₂.tm (L₂.map M₂.inputAlphabet.invFun)
          (some (L₃.map M₂.outputAlphabet.invFun)) s₂) →
        Nonempty (Turing.TM2OutputsInTime M.tm (L₁.map M.inputAlphabet.invFun)
          (some (L₃.map M.outputAlphabet.invFun)) (s₁ + 2 * L₂.length + 2 + s₂)) :=
  let _ := M₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ M₂.inputAlphabet
  ⟨compAuxTM M₁ M₂, fun _ _ _ _ _ ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨compAuxTM_outputsInTime M₁ M₂ h₁ h₂⟩⟩

/-- Time-bounded sequential composition: if `f` is computable in time `T₁`, `g` is computable in
monotone time `T₂`, and `(eb (f a)).length ≤ B₁ (ea a).length`, then `g ∘ f` is computable in
time `fun n ↦ T₁ n + 2 * B₁ n + 2 + T₂ (B₁ n)`. -/
theorem computableInTime_comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {T₁ T₂ : ℕ → ℕ} {f : α → β} {g : β → γ}
    (hf : ComputableInTime ea eb T₁ f) (hg : ComputableInTime eb ec T₂ g)
    (hMono : Monotone T₂) (B₁ : ℕ → ℕ)
    (hB : ∀ a, (eb (f a)).length ≤ B₁ (ea a).length) :
    ComputableInTime ea ec (fun n ↦ T₁ n + 2 * B₁ n + 2 + T₂ (B₁ n)) (g ∘ f) := by
  rcases computableInTime_iff.mp hf with ⟨M₁, hM₁⟩
  rcases computableInTime_iff.mp hg with ⟨M₂, hM₂⟩
  let _ := M₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ M₂.inputAlphabet
  refine computableInTime_iff.mpr ⟨⟨compAuxTM M₁.toTM2ComputableAux M₂.toTM2ComputableAux,
    fun n ↦ T₁ n + 2 * B₁ n + 2 + T₂ (B₁ n), fun a ↦ ?_⟩, fun _ ↦ le_rfl⟩
  have hout := compAuxTM_outputsInTime M₁.toTM2ComputableAux M₂.toTM2ComputableAux
    (M₁.outputsFun a) (M₂.outputsFun (f a))
  refine hout.mono ?_
  have ht1 : M₁.time (ea a).length ≤ T₁ (ea a).length := hM₁ (ea a).length
  have ht2 : M₂.time (eb (f a)).length ≤ T₂ (B₁ (ea a).length) :=
    (hM₂ (eb (f a)).length).trans (hMono (hB a))
  have hb : (eb (f a)).length ≤ B₁ (ea a).length := hB a
  omega

private abbrev ProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6
private abbrev ProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

private abbrev prodΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ | .inr 3 => βΓ | .inr 4 => γΓ | .inr 5 => βΓ ⊕ γΓ

private abbrev ProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

private noncomputable def prodMkAuxProg {αΓ βΓ γΓ : Type}
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux αΓ γΓ) :
    ProdΛ M₁.tm.Λ M₂.tm.Λ →
      TM2.Stmt (prodΓ M₁.tm.Γ M₂.tm.Γ αΓ βΓ γΓ) (ProdΛ M₁.tm.Λ M₂.tm.Λ)
        (M₁.tm.σ × M₂.tm.σ × ProdScratch αΓ (M₁.tm.Γ M₁.tm.k₀) (M₂.tm.Γ M₂.tm.k₀) βΓ γΓ) :=
  let v₀ := (M₁.tm.initialState, M₂.tm.initialState, none)
  let mkScr := fun x ↦ (M₁.tm.initialState, M₂.tm.initialState, x)
  fun
  | .inr 0 => match sampleOpt αΓ with
    | none => .goto (fun _ ↦ .inr 1)
    | some d => .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
        (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
          (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
            (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
  | .inr 1 => transferStmt (.inr 1) (.inl (.inl M₁.tm.k₀)) M₁.inputAlphabet.symm
      (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
      (.inr 1) (some (.inl (.inl M₁.tm.main))) (sampleOpt (M₁.tm.Γ M₁.tm.k₀))
  | .inl (.inl l) => liftStmt (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (M₁.tm.m l)
  | .inr 2 => transferStmt (.inl (.inl M₁.tm.k₁)) (.inr 3) M₁.outputAlphabet
      (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
      (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
      (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
  | .inr 3 => transferStmt (.inr 2) (.inl (.inr M₂.tm.k₀)) M₂.inputAlphabet.symm
      (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
      (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
      (.inr 3) (some (.inl (.inr M₂.tm.main))) (sampleOpt (M₂.tm.Γ M₂.tm.k₀))
  | .inl (.inr l) => liftStmt (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr) (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (M₂.tm.m l)
  | .inr 4 => transferStmt (.inl (.inr M₂.tm.k₁)) (.inr 4) M₂.outputAlphabet
      (fun s ↦ match s.2.2 with
        | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
      (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
      (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
  | .inr 5 => transferStmt (.inr 4) (.inr 5) Sum.inr
      (fun s ↦ match s.2.2 with
        | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
      (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
      (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
  | .inr 6 => transferStmt (.inr 3) (.inr 5) Sum.inl
      (fun s ↦ match s.2.2 with
        | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
      (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
      (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))

private noncomputable def prodMkAuxTM {αΓ βΓ γΓ : Type} [Fintype βΓ] [Fintype γΓ]
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux αΓ γΓ) :
    Turing.TM2ComputableAux αΓ (βΓ ⊕ γΓ) :=
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq
  let _ := M₁.tm.kFin; let _ := M₂.tm.kFin; let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin
  let _ := M₁.tm.σFin; let _ := M₂.tm.σFin; let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ M₁.inputAlphabet
  { tm := { K := ProdK M₁.tm.K M₂.tm.K, k₀ := .inr 0, k₁ := .inr 5,
              Γ := prodΓ M₁.tm.Γ M₂.tm.Γ αΓ βΓ γΓ, Λ := ProdΛ M₁.tm.Λ M₂.tm.Λ, main := .inr 0,
              σ := M₁.tm.σ × M₂.tm.σ × ProdScratch αΓ (M₁.tm.Γ M₁.tm.k₀) (M₂.tm.Γ M₂.tm.k₀) βΓ γΓ,
              initialState := (M₁.tm.initialState, M₂.tm.initialState, none),
              Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prodMkAuxProg M₁ M₂ }
    inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ) }

private noncomputable def prodMkAuxTM_outputsInTime {αΓ βΓ γΓ : Type} [Fintype βΓ] [Fintype γΓ]
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux αΓ γΓ)
    {L : List αΓ} {L₁ : List βΓ} {L₂ : List γΓ} {s₁ s₂ : ℕ}
    (h₁ : Turing.TM2OutputsInTime M₁.tm (L.map M₁.inputAlphabet.invFun)
      (some (L₁.map M₁.outputAlphabet.invFun)) s₁)
    (h₂ : Turing.TM2OutputsInTime M₂.tm (L.map M₂.inputAlphabet.invFun)
      (some (L₂.map M₂.outputAlphabet.invFun)) s₂) :
    Turing.TM2OutputsInTime (prodMkAuxTM M₁ M₂).tm
      (L.map (prodMkAuxTM M₁ M₂).inputAlphabet.invFun)
      (some ((L₁.map Sum.inl ++ L₂.map Sum.inr).map
        (prodMkAuxTM M₁ M₂).outputAlphabet.invFun))
      (4 * L.length + 2 * L₁.length + 2 * L₂.length + s₁ + s₂ + 20) := by
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq
  let _ := M₁.tm.kFin; let _ := M₂.tm.kFin; let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin
  let _ := M₁.tm.σFin; let _ := M₂.tm.σFin; let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ M₁.inputAlphabet
  let K' := ProdK M₁.tm.K M₂.tm.K; let Γ' := prodΓ M₁.tm.Γ M₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ProdΛ M₁.tm.Λ M₂.tm.Λ
  let Scratch := ProdScratch αΓ (M₁.tm.Γ M₁.tm.k₀) (M₂.tm.Γ M₂.tm.k₀) βΓ γΓ
  let σ' := M₁.tm.σ × M₂.tm.σ × Scratch
  let v₀ : σ' := (M₁.tm.initialState, M₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (M₁.tm.initialState, M₂.tm.initialState, x)
  let injK₁ : M₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : M₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : M₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl; let injΛ₂ : M₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog := prodMkAuxProg M₁ M₂
  let in₁ := L.map M₁.inputAlphabet.invFun; let out₁ := L₁.map M₁.outputAlphabet.invFun
  let in₂ := L.map M₂.inputAlphabet.invFun; let out₂ := L₂.map M₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg M₁.tm.Γ M₁.tm.Λ M₁.tm.σ := initList M₁.tm in₁
  let halt₁ : TM2.Cfg M₁.tm.Γ M₁.tm.Λ M₁.tm.σ := haltList M₁.tm out₁
  let init₂ : TM2.Cfg M₂.tm.Γ M₂.tm.Λ M₂.tm.σ := initList M₂.tm in₂
  let halt₂ : TM2.Cfg M₂.tm.Γ M₂.tm.Λ M₂.tm.σ := haltList M₂.tm out₂
  dsimp only [prodMkAuxTM]
  have hmap_in : L.map (Equiv.refl αΓ).invFun = L := List.map_id L
  have hmap_out : (L₁.map Sum.inl ++ L₂.map Sum.inr).map (Equiv.refl (βΓ ⊕ γΓ)).invFun =
      L₁.map Sum.inl ++ L₂.map Sum.inr := List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1, (flip bind (TM2.step prog))^[s]
      (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
      some ⟨some (.inr 1), v₀,
        Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
          (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, prodMkAuxProg, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1, (flip bind (TM2.step prog))^[s]
          (some ⟨some (.inr 0), v₀,
            Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
              (.inr 1) r₁⟩) =
          some ⟨some (.inr 1), v₀, Function.update (Function.update emptyStk (.inr 2)
            (u.reverse ++ r₂)) (.inr 1) (u.reverse ++ r₁)⟩ := fun u ↦ by
        induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, prodMkAuxProg, ha, TM2.stepAux, v₀]
          exact congrArg some (cfg_ext rfl rfl fun
            | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
        | cons x xs ih =>
          intro r₁ r₂; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons,
            List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, prodMkAuxProg, ha, TM2.stepAux, v₀]
          exact congrArg some (cfg_ext rfl rfl fun
            | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
      rw [show Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] from funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl]
      simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  rw [show Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ M₁.tm.k₀) [] from funext fun
        | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₀ <;> [subst hk; skip] <;>
            simp [base₂, emptyStk, injK₁, *]
        | .inl (.inr _) => rfl | .inr j => by fin_cases j <;> rfl] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ M₁.tm.k₀) (fun h ↦ nomatch h)
    M₁.inputAlphabet.symm (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ M₁.tm.main)) (sampleOpt (M₁.tm.Γ M₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ M₁.tm.k₀)))
  rw [show L.reverse.reverse.map M₁.inputAlphabet.symm ++ [] = in₁ by simp [in₁],
    List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (M₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k | .inr 2 => L.reverse | _ => []
  rw [show (⟨some (injΛ₁ M₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ M₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, M₂.tm.initialState, none)) mkStk₁ init₁
    from cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
        by_cases hk : k = M₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
      | .inl (.inr _) => rfl | .inr j => by fin_cases j <;> rfl] at hp1
  have hinj₁ : Function.Injective injK₁ := Sum.inl_injective.comp Sum.inl_injective
  have hinj₂ : Function.Injective injK₂ := Sum.inl_injective.comp Sum.inr_injective
  have hp2 : ∃ s ≤ s₁, (flip bind (TM2.step prog))^[s]
      (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
        (fun v ↦ (v, M₂.tm.initialState, none)) mkStk₁ init₁)) =
      some (liftCfg injK₁ injΛ₁ (some (.inr 2))
        (fun v ↦ (v, M₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨h₁.steps, h₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, M₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (update_inj_eq (Γ' := Γ') injK₁ hinj₁ mkStk₁ (fun _ _ ↦ rfl) fun
        | _, _, .inl (.inl j), h => (h j rfl).elim
        | _, _, .inl (.inr _), _ => rfl | _, _, .inr j, _ => by fin_cases j <;> rfl)
      (M₁.tm.m : M₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) M₁.tm.Λ M₁.tm.σ) prog (fun _ ↦ rfl)
      h₁.steps (by exact h₁.evals_in_steps)⟩
  rw [show liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, M₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ M₁.tm.k₁) out₁) (.inr 3) []⟩
    from cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk, injK₁, Function.comp_apply]
        rw [Function.update_of_ne (by simp)]
        by_cases hk : k = M₁.tm.k₁
        · subst hk; simp
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
            dite_eq_right hk, Function.update_of_ne (by simp)]
      | .inl (.inr _) => rfl | .inr j => by fin_cases j <;> rfl] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ M₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    M₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ M₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  rw [show out₁.reverse.map M₁.outputAlphabet ++ [] = L₁.reverse by
    simp [out₁, ← List.map_reverse]] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (L₁.reverse : List (Γ' (.inr 3)))
  rw [show Function.update (Function.update base₂ (injK₁ M₁.tm.k₁) []) (.inr 3) L₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ M₂.tm.k₀) [] from funext fun
        | .inl (.inl k) => by by_cases hk : k = M₁.tm.k₁ <;> [subst hk; skip] <;>
            simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
        | .inl (.inr k) => by by_cases hk : k = M₂.tm.k₀ <;> [subst hk; skip] <;>
            simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
        | .inr j => by fin_cases j <;> rfl] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ M₂.tm.k₀) (fun h ↦ nomatch h)
    M₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ M₂.tm.main)) (sampleOpt (M₂.tm.Γ M₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ M₂.tm.k₀)))
  rw [show L.reverse.reverse.map M₂.inputAlphabet.symm ++ [] = in₂ by simp [in₂],
    List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (M₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k | .inr 3 => L₁.reverse | _ => []
  rw [show (⟨some (injΛ₂ M₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ M₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (M₁.tm.initialState, v, none)) mkStk₂ init₂
    from cfg_ext rfl rfl fun
      | .inl (.inl _) => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂,
          Function.comp_apply]
        by_cases hk : k = M₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
      | .inr j => by fin_cases j <;> rfl] at hp4
  have hp5 : ∃ s ≤ s₂, (flip bind (TM2.step prog))^[s]
      (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
        (fun v ↦ (M₁.tm.initialState, v, none)) mkStk₂ init₂)) =
      some (liftCfg injK₂ injΛ₂ (some (.inr 4))
        (fun v ↦ (M₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨h₂.steps, h₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (M₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (update_inj_eq (Γ' := Γ') injK₂ hinj₂ mkStk₂ (fun _ _ ↦ rfl) fun
        | _, _, .inl (.inl _), _ => rfl | _, _, .inl (.inr j), h => (h j rfl).elim
        | _, _, .inr j, _ => by fin_cases j <;> rfl)
      (M₂.tm.m : M₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) M₂.tm.Λ M₂.tm.σ) prog (fun _ ↦ rfl)
      h₂.steps (by exact h₂.evals_in_steps)⟩
  rw [show liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (M₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ M₂.tm.k₁) out₂) (.inr 4) []⟩
    from cfg_ext rfl rfl fun
      | .inl (.inl _) => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk, injK₂,
          Function.comp_apply]
        rw [Function.update_of_ne (by simp)]
        by_cases hk : k = M₂.tm.k₁
        · subst hk; simp
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
            dite_eq_right hk, Function.update_of_ne (by simp)]
      | .inr j => by fin_cases j <;> rfl] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ M₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    M₂.outputAlphabet (fun s ↦ match s.2.2 with
      | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ M₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  rw [show out₂.reverse.map M₂.outputAlphabet ++ [] = L₂.reverse by
    simp [out₂, ← List.map_reverse]] at hp6
  rw [show Function.update (Function.update baseOut₁ (injK₂ M₂.tm.k₁) []) (.inr 4) L₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (L₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] from funext fun
        | .inl (.inl _) => rfl
        | .inl (.inr k) => by by_cases hk : k = M₂.tm.k₁ <;> [subst hk; skip] <;>
            simp [baseOut₁, emptyStk, injK₂, *]
        | .inr j => by fin_cases j <;> rfl] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with
      | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (L₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  rw [show Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (L₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (L₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (L₂.map Sum.inr) from funext fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with
      | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (L₁.reverse : List (Γ' (.inr 3))) (L₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  rw [show Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (L₁.map Sum.inl ++ L₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (L₁.map Sum.inl ++ L₂.map Sum.inr) from funext fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl] at hp8
  have hev_final : ∃ s ≤ 4 * L.length + 2 * L₁.length + 2 * L₂.length + s₁ + s₂ + 20,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀,
          Function.update emptyStk (.inr 5) (L₁.map Sum.inl ++ L₂.map Sum.inr)⟩ := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
      (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
        hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7) hp8 with ⟨s, hs, hev⟩
    have hout₁_len : out₁.length = L₁.length := by simp [out₁]
    have hout₂_len : out₂.length = L₂.length := by simp [out₂]
    exact ⟨s, hs.trans (by omega), hev⟩
  exact @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' inferInstance Λ' _ (.inr 0) σ' _ v₀
    prog (L : List (Γ' (.inr 0))) (L₁.map Sum.inl ++ L₂.map Sum.inr : List (Γ' (.inr 5)))
    (4 * L.length + 2 * L₁.length + 2 * L₂.length + s₁ + s₂ + 20)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (L₁.map Sum.inl ++ L₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl
      | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl
      | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    hev_final

/-- Pointwise runtime Cartesian pairing for multi-stack Turing machines: given `M₁` and `M₂`,
there exists a pairing machine mapping `L` to `L₁.map Sum.inl ++ L₂.map Sum.inr` in at most
`4 * L.length + 2 * L₁.length + 2 * L₂.length + s₁ + s₂ + 20` steps. -/
theorem tm2ProdMkOutputsInTime {αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    (M₁ : Turing.TM2ComputableAux αΓ βΓ) (M₂ : Turing.TM2ComputableAux αΓ γΓ) :
    ∃ M : Turing.TM2ComputableAux αΓ (βΓ ⊕ γΓ),
      ∀ (L : List αΓ) (L₁ : List βΓ) (L₂ : List γΓ) (s₁ s₂ : ℕ),
        Nonempty (Turing.TM2OutputsInTime M₁.tm (L.map M₁.inputAlphabet.invFun)
          (some (L₁.map M₁.outputAlphabet.invFun)) s₁) →
        Nonempty (Turing.TM2OutputsInTime M₂.tm (L.map M₂.inputAlphabet.invFun)
          (some (L₂.map M₂.outputAlphabet.invFun)) s₂) →
        Nonempty (Turing.TM2OutputsInTime M.tm (L.map M.inputAlphabet.invFun)
          (some ((L₁.map Sum.inl ++ L₂.map Sum.inr).map M.outputAlphabet.invFun))
          (4 * L.length + 2 * L₁.length + 2 * L₂.length + s₁ + s₂ + 20)) :=
  let _ := Fintype.ofFinite βΓ; let _ := Fintype.ofFinite γΓ
  ⟨prodMkAuxTM M₁ M₂, fun _ _ _ _ _ ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨prodMkAuxTM_outputsInTime M₁ M₂ h₁ h₂⟩⟩

/-! ### Explicit Unary Exponentiation Machine (`powUnaryAuxTM`) -/

private abbrev powΓ : Fin 6 → Type
  | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 | 5 => Unit

private def powProg : Fin 7 → TM2.Stmt powΓ (Fin 7) (Option (Unit ⊕ Unit))
  | 0 => .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.push 3 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 1))))
  | 1 => .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 6)))
  | 2 => .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)) (.load (fun _ ↦ none) (.goto fun _ ↦ 5)))
  | 3 => .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 4 (fun _ ↦ ()) (.push 5 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 4 => .pop 4 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 5 => .pop 5 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 5)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 6 => .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 6)) (.load (fun _ ↦ none) .halt))

private def powCfg (l : Option (Fin 7)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ n₅ : ℕ) :
    TM2.Cfg powΓ (Fin 7) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ () | 5 => List.replicate n₅ ()⟩

/-- Explicit six-stack `FinTM2` machine computing unary exponentiation `(m, r) ↦ m ^ r` under
`encodeProdList unaryUnit unaryUnit`. -/
noncomputable def powUnaryAuxTM : Turing.TM2ComputableAux (Unit ⊕ Unit) Unit where
  tm :=
    { K := Fin 6, k₀ := 0, k₁ := 3, Γ := powΓ, Λ := Fin 7, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := powProg }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit

/-- Pointwise step bound for `powUnaryAuxTM`: on `(p.1, p.2)`, `powUnaryAuxTM` outputs
`unaryUnit (p.1 ^ p.2)` in at most
`8 * (p.2 + 1) * (p.1 + 2) * (p.1 ^ p.2 + 1) + 4 * (p.1 + p.2) + 20` steps. -/
noncomputable def powUnaryAuxTM_outputsInTime (p : ℕ × ℕ) :
    Turing.TM2OutputsInTime powUnaryAuxTM.tm
      ((encodeProdList unaryUnit unaryUnit p).map powUnaryAuxTM.inputAlphabet.invFun)
      (some ((unaryUnit (p.1 ^ p.2)).map powUnaryAuxTM.outputAlphabet.invFun))
      (8 * (p.2 + 1) * (p.1 + 2) * (p.1 ^ p.2 + 1) + 4 * (p.1 + p.2) + 20) := by
  rcases p with ⟨m, r⟩
  let L := encodeProdList unaryUnit unaryUnit (m, r)
  dsimp only [powUnaryAuxTM]
  have hmi : L.map (Equiv.refl (Unit ⊕ Unit)).invFun = L := List.map_id L
  have hmo : (unaryUnit (m ^ r)).map (Equiv.refl Unit).invFun = unaryUnit (m ^ r) := List.map_id _
  rw [hmi, hmo]
  have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 0) u a b 0 0 0)) =
        some (powCfg (some 1) []
          (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 1 0 0) := by
    intro u; induction u with
    | nil => intro a b; exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | cons x xs ih =>
      intro a b; rw [List.length_cons, Nat.add_right_comm]
      rcases x with ⟨⟩ | ⟨⟩
      · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
          Sum.isRight_inl, Bool.false_eq_true]
        rw [show a + ((xs.filter Sum.isLeft).length + 1) =
          (a + 1) + (xs.filter Sum.isLeft).length by omega]
        exact exists_iterate_step_of (ih (a + 1) b) (congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [powProg, TM2.stepAux, powCfg, List.replicate_succ]))
      · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
          Sum.isRight_inr, List.length_cons]
        rw [show b + ((xs.filter Sum.isRight).length + 1) =
          (b + 1) + (xs.filter Sum.isRight).length by omega]
        exact exists_iterate_step_of (ih a (b + 1)) (congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [powProg, TM2.stepAux, powCfg, List.replicate_succ]))
  have hmove1 : ∀ (k r' acc mbak nacc : ℕ), ∃ s ≤ k + 1,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 3) [] k r' acc mbak nacc)) =
        some (powCfg (some 4) [] 0 r' acc (mbak + k) (nacc + k)) := fun k ↦ by
    induction k with
    | zero => intro r' acc mbak nacc; exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ k ih =>
      intro r' acc mbak nacc; rw [Nat.add_right_comm]
      have heq := ih r' acc (mbak + 1) (nacc + 1)
      rw [show mbak + 1 + k = mbak + (k + 1) by omega,
        show nacc + 1 + k = nacc + (k + 1) by omega] at heq
      exact exists_iterate_step_of heq (congrArg some (cfg_ext rfl rfl fun i ↦ by
        fin_cases i <;> simp [powProg, TM2.stepAux, powCfg, List.replicate_succ]))
  have hrest1 : ∀ (mbak k r' acc nacc : ℕ), ∃ s ≤ mbak + 1,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 4) [] k r' acc mbak nacc)) =
        some (powCfg (some 2) [] (k + mbak) r' acc 0 nacc) := fun mbak ↦ by
    induction mbak with
    | zero => intro k r' acc nacc; exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ mbak ih =>
      intro k r' acc nacc; rw [Nat.add_right_comm]
      have heq := ih (k + 1) r' acc nacc
      rw [show k + 1 + mbak = k + (mbak + 1) by omega] at heq
      exact exists_iterate_step_of heq (congrArg some (cfg_ext rfl rfl fun i ↦ by
        fin_cases i <;> simp [powProg, TM2.stepAux, powCfg, List.replicate_succ]))
  have hmul : ∀ (acc r' nacc : ℕ), ∃ s ≤ acc * (2 * m + 3) + 1,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 2) [] m r' acc 0 nacc)) =
        some (powCfg (some 5) [] m r' 0 0 (nacc + acc * m)) := fun acc ↦ by
    induction acc with
    | zero =>
      intro r' nacc; simp only [Nat.zero_mul, Nat.add_zero]
      exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ acc ih =>
      intro r' nacc
      have hst : TM2.step powProg (powCfg (some 2) [] m r' (acc + 1) 0 nacc) =
          some (powCfg (some 3) [] m r' acc 0 nacc) := congrArg some (cfg_ext rfl rfl fun i ↦ by
        fin_cases i <;> simp [powProg, TM2.stepAux, powCfg])
      have h1 := hmove1 m r' acc 0 nacc; rw [Nat.zero_add] at h1
      have h2 := hrest1 m 0 r' acc (nacc + m); rw [Nat.zero_add] at h2
      have h3 := ih r' (nacc + m)
      rw [show nacc + m + acc * m = nacc + (acc + 1) * m by rw [Nat.succ_mul]; omega] at h3
      rcases exists_iterate_step hst (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
        with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul acc (2 * m + 3)]; omega), hev⟩
  have hcopy : ∀ (nacc r' acc : ℕ), ∃ s ≤ nacc + 1,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 5) [] m r' acc 0 nacc)) =
        some (powCfg (some 1) [] m r' (acc + nacc) 0 0) := fun nacc ↦ by
    induction nacc with
    | zero => intro r' acc; exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ nacc ih =>
      intro r' acc; rw [Nat.add_right_comm]
      have heq := ih r' (acc + 1); rw [show acc + 1 + nacc = acc + (nacc + 1) by omega] at heq
      exact exists_iterate_step_of heq (congrArg some (cfg_ext rfl rfl fun i ↦ by
        fin_cases i <;> simp [powProg, TM2.stepAux, powCfg, List.replicate_succ]))
  have houter : ∀ (r' acc : ℕ),
      ∃ s ≤ r' * (4 * (m + 2) * (max acc (acc * m ^ r') + 1)) + 1,
        (flip bind (TM2.step powProg))^[s] (some (powCfg (some 1) [] m r' acc 0 0)) =
          some (powCfg (some 6) [] m 0 (acc * m ^ r') 0 0) := fun r' ↦ by
    induction r' with
    | zero =>
      intro acc; simp only [Nat.zero_mul, Nat.zero_add, pow_zero, mul_one]
      exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ r' ih =>
      intro acc
      have hst : TM2.step powProg (powCfg (some 1) [] m (r' + 1) acc 0 0) =
          some (powCfg (some 2) [] m r' acc 0 0) := congrArg some (cfg_ext rfl rfl fun i ↦ by
        fin_cases i <;> simp [powProg, TM2.stepAux, powCfg])
      have h1 := hmul acc r' 0; rw [Nat.zero_add] at h1
      have h2 := hcopy (acc * m) r' 0; rw [Nat.zero_add] at h2
      have h3 := ih (acc * m)
      rw [show acc * m * m ^ r' = acc * m ^ (r' + 1) by rw [pow_succ', mul_assoc]] at h3
      rcases exists_iterate_step hst (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
        with ⟨s, hs, hev⟩
      let B := max acc (acc * m ^ (r' + 1))
      have hacc : acc ≤ B := le_max_left _ _
      have haccm : acc * m ≤ B := by
        rcases m with _ | m
        · simp
        · exact le_max_of_le_right
            (Nat.mul_le_mul_left acc (Nat.le_self_pow (Nat.succ_ne_zero _) _))
      have hmax : max (acc * m) (acc * m ^ (r' + 1)) ≤ B := max_le haccm (le_max_right _ _)
      have hstep_bd : acc * (2 * m + 3) + acc * m + 4 ≤ 4 * (m + 2) * (B + 1) := by
        have h1' : acc * (2 * m + 3) ≤ B * (2 * m + 3) := Nat.mul_le_mul_right _ hacc
        have h2' : acc * m ≤ B * m := Nat.mul_le_mul_right _ hacc
        have h3' : B * (3 * m + 4) ≤ 4 * (m + 2) * B :=
          (Nat.mul_le_mul_left B (by omega : 3 * m + 4 ≤ 4 * (m + 2))).trans (by rw [mul_comm])
        have h5' : 4 * (m + 2) * (B + 1) = 4 * (m + 2) * B + 4 * (m + 2) := by
          rw [Nat.mul_add, Nat.mul_one]
        have h6' : B * (3 * m + 4) = B * (2 * m + 3) + B * m + B := by
          rw [show 3 * m + 4 = (2 * m + 3) + m + 1 by omega,
            Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      have htail : r' * (4 * (m + 2) * (max (acc * m) (acc * m ^ (r' + 1)) + 1)) ≤
          r' * (4 * (m + 2) * (B + 1)) :=
        Nat.mul_le_mul_left r' (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmax 1))
      have hcomb : acc * (2 * m + 3) + 1 + (acc * m + 1) +
          (r' * (4 * (m + 2) * (max (acc * m) (acc * m ^ (r' + 1)) + 1)) + 1) + 1 ≤
          (r' + 1) * (4 * (m + 2) * (B + 1)) + 1 := by
        rw [Nat.add_one_mul r' (4 * (m + 2) * (B + 1))]; omega
      exact ⟨s, hs.trans hcomb, hev⟩
  have hclear : ∀ (k acc : ℕ), ∃ s ≤ k + 1,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 6) [] k 0 acc 0 0)) =
        some (powCfg none [] 0 0 acc 0 0) := fun k ↦ by
    induction k with
    | zero => intro acc; exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ k ih =>
      intro acc; rw [Nat.add_right_comm]
      exact exists_iterate_step_of (ih acc) (congrArg some (cfg_ext rfl rfl fun i ↦ by
        fin_cases i <;> simp [powProg, TM2.stepAux, powCfg]))
  have hs0 := hsplit L 0 0
  have hfl : (L.filter Sum.isLeft).length = m := by
    simp [L, encodeProdList_apply, List.filter_append, List.filter_map, Function.comp_def]
  have hfr : (L.filter Sum.isRight).length = r := by
    simp [L, encodeProdList_apply, List.filter_append, List.filter_map, Function.comp_def]
  rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
  have ho0 := houter r 1; rw [Nat.one_mul] at ho0
  have hev_final : ∃ s ≤ 8 * (r + 1) * (m + 2) * (m ^ r + 1) + 4 * (m + r) + 20,
      (flip bind (TM2.step powProg))^[s] (some (powCfg (some 0) L 0 0 0 0 0)) =
        some (powCfg none [] 0 0 (m ^ r) 0 0) := by
    rcases exists_iterate_trans (exists_iterate_trans hs0 ho0) (hclear m (m ^ r))
      with ⟨s, hs, hev⟩
    have hlen : L.length = m + r := by simp [L]
    have hmax1 : max 1 (m ^ r) + 1 ≤ 2 * (m ^ r + 1) := by
      have : max 1 (m ^ r) ≤ m ^ r + 1 := max_le (by omega) (by omega)
      omega
    have hmul_bd : r * (4 * (m + 2) * (max 1 (m ^ r) + 1)) ≤
        8 * (r + 1) * (m + 2) * (m ^ r + 1) := by
      have h1 : 4 * (m + 2) * (max 1 (m ^ r) + 1) ≤ 8 * (m + 2) * (m ^ r + 1) :=
        (Nat.mul_le_mul_left _ hmax1).trans_eq (by
          rw [← Nat.mul_assoc, Nat.mul_right_comm 4 (m + 2) 2])
      calc r * (4 * (m + 2) * (max 1 (m ^ r) + 1))
        _ ≤ r * (8 * (m + 2) * (m ^ r + 1)) := Nat.mul_le_mul_left r h1
        _ ≤ (r + 1) * (8 * (m + 2) * (m ^ r + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 8 * (r + 1) * (m + 2) * (m ^ r + 1) := by ac_rfl
    exact ⟨s, hs.trans (by omega), hev⟩
  have hres := @outputsInTimeOfExists (Fin 6) _ _ 0 3 powΓ inferInstance (Fin 7) _ 0
    (Option (Unit ⊕ Unit)) _ none powProg (L : List (powΓ 0))
    (List.replicate (m ^ r) () : List (powΓ 3))
    (8 * (r + 1) * (m + 2) * (m ^ r + 1) + 4 * (m + r) + 20)
    (powCfg (some 0) L 0 0 0 0 0) (powCfg none [] 0 0 (m ^ r) 0 0)
    ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl; rfl]⟩
    ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim; rfl; rfl]⟩
    hev_final
  rwa [← unaryUnit_def] at hres

/-- Existential pointwise runtime statement for unary exponentiation `(p.1, p.2) ↦ p.1 ^ p.2`. -/
theorem powUnary_computableInTime_pointwise :
    ∃ M : Turing.TM2ComputableAux (Unit ⊕ Unit) Unit, ∀ p : ℕ × ℕ,
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((encodeProdList unaryUnit unaryUnit p).map M.inputAlphabet.invFun)
        (some ((unaryUnit (p.1 ^ p.2)).map M.outputAlphabet.invFun))
        (8 * (p.2 + 1) * (p.1 + 2) * (p.1 ^ p.2 + 1) + 4 * (p.1 + p.2) + 20)) :=
  ⟨powUnaryAuxTM, fun p ↦ ⟨powUnaryAuxTM_outputsInTime p⟩⟩

/-! ### Quasi-Polynomial Solver Argument Preparation (`M_prep`) -/

/-- VC-dimension threshold parameter `Nat.log 2 #I.1.2 + 1` for `I : TransHypInstance`. -/
def quasiPolyK (I : TransHypInstance) : ℕ := Nat.log 2 #I.1.2 + 1

/-- Definitional unfolding of `quasiPolyK`. -/
lemma quasiPolyK_def (I : TransHypInstance) : quasiPolyK I = Nat.log 2 #I.1.2 + 1 := by rfl

/-- Step budget `(I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k` at `k = quasiPolyK I`. -/
def quasiPolyB (I : TransHypInstance) : ℕ :=
  (I.1.1 + 1) ^ quasiPolyK I + 2 ^ quasiPolyK I + (#I.2.2 + 1) ^ quasiPolyK I

/-- Definitional unfolding of `quasiPolyB`. -/
lemma quasiPolyB_def (I : TransHypInstance) :
    quasiPolyB I =
      (I.1.1 + 1) ^ quasiPolyK I + 2 ^ quasiPolyK I + (#I.2.2 + 1) ^ quasiPolyK I := by rfl

/-- Prepared arguments `((quasiPolyK I, quasiPolyB I), I)` for `solveTransHypBudgeted`. -/
def quasiPolyArgs (I : TransHypInstance) : (ℕ × ℕ) × TransHypInstance :=
  ((quasiPolyK I, quasiPolyB I), I)

/-- Definitional unfolding of `quasiPolyArgs`. -/
lemma quasiPolyArgs_def (I : TransHypInstance) :
    quasiPolyArgs I = ((quasiPolyK I, quasiPolyB I), I) := by rfl

private abbrev TransHypΓ := ((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool)

private abbrev addΓ : Bool → Type
  | false => Unit ⊕ Unit | true => Unit

private def addProg : Unit → TM2.Stmt addΓ Unit (Option (Unit ⊕ Unit))
  | () => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.push true (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ ())))
      (.load (fun _ ↦ none) .halt))

private noncomputable def addAuxTM : Turing.TM2ComputableAux (Unit ⊕ Unit) Unit where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := addΓ, Λ := Unit, main := (),
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := addProg }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private noncomputable def addAuxTM_outputsInTime (a b : ℕ) :
    Turing.TM2OutputsInTime addAuxTM.tm
      ((encodeProdList unaryUnit unaryUnit (a, b)).map addAuxTM.inputAlphabet.invFun)
      (some ((unaryUnit (a + b)).map addAuxTM.outputAlphabet.invFun)) (a + b + 1) := by
  let L := encodeProdList unaryUnit unaryUnit (a, b)
  dsimp only [addAuxTM]
  have hmi : L.map (Equiv.refl (Unit ⊕ Unit)).invFun = L := List.map_id L
  have hmo : (unaryUnit (a + b)).map (Equiv.refl Unit).invFun = unaryUnit (a + b) := List.map_id _
  rw [hmi, hmo]
  have hrun : ∀ (u : List (Unit ⊕ Unit)) (acc : ℕ), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step addProg))^[s]
        (some ⟨some (), none, fun | false => u | true => List.replicate acc ()⟩) =
        some ⟨none, none, fun | false => [] | true => List.replicate (acc + u.length) ()⟩ := by
    intro u; induction u with
    | nil => intro acc; exact exists_iterate_step_of ⟨0, Nat.zero_le _, rfl⟩ (
        congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
    | cons _ xs ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm]
      have h := ih (acc + 1)
      rw [show acc + 1 + xs.length = acc + (xs.length + 1) by omega] at h
      exact exists_iterate_step_of h (congrArg some (cfg_ext rfl rfl fun k ↦ by
        cases k <;> simp [addProg, TM2.stepAux, List.replicate_succ]))
  have hL : L.length = a + b := by simp [L]
  have hr := hrun L 0; rw [Nat.zero_add, hL] at hr
  have hres := @outputsInTimeOfExists Bool _ _ false true addΓ inferInstance Unit _ ()
    (Option (Unit ⊕ Unit)) _ none addProg L (List.replicate (a + b) ()) (a + b + 1)
    ⟨some (), none, fun | false => L | true => []⟩
    ⟨none, none, fun | false => [] | true => List.replicate (a + b) ()⟩
    ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
    ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ hr
  rwa [← unaryUnit_def] at hres

private noncomputable def prepKTM :
    TM2ComputableInPolyTime encodeTransHyp unaryUnit quasiPolyK :=
  Classical.choice <| computableInPolyTime_iff.mp <|
    (((computableInPolyTime_fst_transHyp.comp computableInPolyTime_numEdges_finHypergraph).comp
      computableInPolyTime_log2_unary).comp computableInPolyTime_succ_unary).of_eq fun I ↦ by
        rw [quasiPolyK_def]; rfl

private noncomputable def prepF1TM :
    TM2ComputableInPolyTime encodeTransHyp (encodeProdList unaryUnit unaryUnit)
      (fun I ↦ (I.1.1 + 1, quasiPolyK I)) :=
  Classical.choice <| computableInPolyTime_iff.mp <|
    (((computableInPolyTime_fst_transHyp.comp
      computableInPolyTime_numVertices_finHypergraph).comp
      computableInPolyTime_succ_unary).prodMk (computableInPolyTime_iff.mpr ⟨prepKTM⟩))

private noncomputable def prepF2TM :
    TM2ComputableInPolyTime encodeTransHyp (encodeProdList unaryUnit unaryUnit)
      (fun I ↦ (2, quasiPolyK I)) :=
  Classical.choice <| computableInPolyTime_iff.mp <|
    ((computableInPolyTime_const encodeTransHyp unaryUnit 2).prodMk
      (computableInPolyTime_iff.mpr ⟨prepKTM⟩))

private noncomputable def prepF3TM :
    TM2ComputableInPolyTime encodeTransHyp (encodeProdList unaryUnit unaryUnit)
      (fun I ↦ (#I.2.2 + 1, quasiPolyK I)) :=
  Classical.choice <| computableInPolyTime_iff.mp <|
    (((computableInPolyTime_snd_transHyp.comp
      computableInPolyTime_numEdges_finHypergraph).comp
      computableInPolyTime_succ_unary).prodMk (computableInPolyTime_iff.mpr ⟨prepKTM⟩))

private noncomputable def prepPow1TM : Turing.TM2ComputableAux TransHypΓ Unit :=
  compAuxTM prepF1TM.toTM2ComputableAux powUnaryAuxTM
private noncomputable def prepPow2TM : Turing.TM2ComputableAux TransHypΓ Unit :=
  compAuxTM prepF2TM.toTM2ComputableAux powUnaryAuxTM
private noncomputable def prepPow3TM : Turing.TM2ComputableAux TransHypΓ Unit :=
  compAuxTM prepF3TM.toTM2ComputableAux powUnaryAuxTM
private noncomputable def prepP12TM : Turing.TM2ComputableAux TransHypΓ Unit :=
  compAuxTM (prodMkAuxTM prepPow1TM prepPow2TM) addAuxTM
private noncomputable def prepBTM : Turing.TM2ComputableAux TransHypΓ Unit :=
  compAuxTM (prodMkAuxTM prepP12TM prepPow3TM) addAuxTM
private noncomputable def prepKBTM : Turing.TM2ComputableAux TransHypΓ (Unit ⊕ Unit) :=
  prodMkAuxTM prepKTM.toTM2ComputableAux prepBTM

/-- Explicit `FinTM2` machine preparing `quasiPolyArgs I = ((quasiPolyK I, quasiPolyB I), I)`
under `encodeTransHyp` and
`encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp`. -/
noncomputable def M_prep :
    Turing.TM2ComputableAux
      (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool))
      ((Unit ⊕ Unit) ⊕ (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool))) :=
  prodMkAuxTM prepKBTM (idComputableInPolyTime encodeTransHyp).toTM2ComputableAux

private lemma exists_poly_le_mul_pow (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rcases hr with ⟨C₁, d₁, hr⟩; rcases hs with ⟨C₂, d₂, hs⟩
    refine ⟨C₁ + C₂, max d₁ d₂, fun n ↦ ?_⟩
    simp only [Polynomial.eval_add]
    have h1 := (hr n).trans
      (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)))
    have h2 := (hs n).trans
      (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)))
    rw [Nat.add_mul]; omega
  | monomial k c =>
    refine ⟨c, k, fun n ↦ ?_⟩
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

/-- Pointwise step bound for `M_prep` on any `I : TransHypInstance` in terms of `I.1.1`,
`#I.1.2`, `#I.2.2`, `(encodeTransHyp I).length`, and `quasiPolyB I`. -/
theorem M_prep_outputsInTime :
    ∃ C₀ d₀ : ℕ, ∀ I : TransHypInstance,
      Nonempty (Turing.TM2OutputsInTime M_prep.tm
        ((encodeTransHyp I).map M_prep.inputAlphabet.invFun)
        (some ((encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp
          (quasiPolyArgs I)).map M_prep.outputAlphabet.invFun))
        (C₀ * ((encodeTransHyp I).length + 2) ^ d₀ +
          16 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 12) * (quasiPolyB I + 1))) := by
  let P0 : Polynomial ℕ :=
    prepKTM.time + prepF1TM.time + prepF2TM.time + prepF3TM.time +
      Polynomial.C 60 * Polynomial.X + Polynomial.C 300
  obtain ⟨C₀, d₀, hP0⟩ := exists_poly_le_mul_pow P0
  refine ⟨C₀, d₀, fun I ↦ ⟨?_⟩⟩
  have hp1_out := compAuxTM_outputsInTime prepF1TM.toTM2ComputableAux powUnaryAuxTM
    (prepF1TM.outputsFun I) (powUnaryAuxTM_outputsInTime (I.1.1 + 1, quasiPolyK I))
  have hp2_out := compAuxTM_outputsInTime prepF2TM.toTM2ComputableAux powUnaryAuxTM
    (prepF2TM.outputsFun I) (powUnaryAuxTM_outputsInTime (2, quasiPolyK I))
  have hp3_out := compAuxTM_outputsInTime prepF3TM.toTM2ComputableAux powUnaryAuxTM
    (prepF3TM.outputsFun I) (powUnaryAuxTM_outputsInTime (#I.2.2 + 1, quasiPolyK I))
  have h12 := prodMkAuxTM_outputsInTime prepPow1TM prepPow2TM hp1_out hp2_out
  rw [← encodeProdList_apply] at h12
  have hp12_out := compAuxTM_outputsInTime (prodMkAuxTM prepPow1TM prepPow2TM) addAuxTM
    h12 (addAuxTM_outputsInTime ((I.1.1 + 1) ^ quasiPolyK I) (2 ^ quasiPolyK I))
  have h123 := prodMkAuxTM_outputsInTime prepP12TM prepPow3TM hp12_out hp3_out
  rw [← encodeProdList_apply] at h123
  have hB_out := compAuxTM_outputsInTime (prodMkAuxTM prepP12TM prepPow3TM) addAuxTM
    h123 (addAuxTM_outputsInTime ((I.1.1 + 1) ^ quasiPolyK I + 2 ^ quasiPolyK I)
      ((#I.2.2 + 1) ^ quasiPolyK I))
  have hkB_out := prodMkAuxTM_outputsInTime prepKTM.toTM2ComputableAux prepBTM
    (prepKTM.outputsFun I) hB_out
  rw [← encodeProdList_apply] at hkB_out
  have hprep_out := prodMkAuxTM_outputsInTime prepKBTM
    (idComputableInPolyTime encodeTransHyp).toTM2ComputableAux
    hkB_out ((idComputableInPolyTime encodeTransHyp).outputsFun I)
  rw [← encodeProdList_apply] at hprep_out
  have harg_eq :
      ((quasiPolyK I,
        (I.1.1 + 1) ^ quasiPolyK I + 2 ^ quasiPolyK I + (#I.2.2 + 1) ^ quasiPolyK I), I) =
        quasiPolyArgs I := by
    rw [quasiPolyArgs_def, quasiPolyB_def]
  dsimp only [id_eq] at hprep_out
  rw [harg_eq] at hprep_out
  refine hprep_out.mono ?_
  have hlenI : I.1.1 ≤ (encodeTransHyp I).length ∧ #I.1.2 ≤ (encodeTransHyp I).length ∧
      #I.2.2 ≤ (encodeTransHyp I).length := by
    simp only [length_encodeTransHyp]; omega
  have hk_le : quasiPolyK I ≤ (encodeTransHyp I).length + 1 := by
    rw [quasiPolyK_def]; exact Nat.add_le_add_right ((Nat.log_le_self 2 #I.1.2).trans hlenI.2.1) 1
  have hB_eq : (I.1.1 + 1) ^ quasiPolyK I + 2 ^ quasiPolyK I + (#I.2.2 + 1) ^ quasiPolyK I =
      quasiPolyB I := (quasiPolyB_def I).symm
  have hpB : (I.1.1 + 1) ^ quasiPolyK I ≤ quasiPolyB I ∧ 2 ^ quasiPolyK I ≤ quasiPolyB I ∧
      (#I.2.2 + 1) ^ quasiPolyK I ≤ quasiPolyB I :=
    ⟨by rw [quasiPolyB_def]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
     by rw [quasiPolyB_def]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
     by rw [quasiPolyB_def]; exact Nat.le_add_left _ _⟩
  have hk' : quasiPolyK I + 1 = Nat.log 2 #I.1.2 + 2 := by rw [quasiPolyK_def]
  have hp1_bd : 8 * (quasiPolyK I + 1) * (I.1.1 + 1 + 2) * ((I.1.1 + 1) ^ quasiPolyK I + 1) ≤
      8 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + 3) * (quasiPolyB I + 1) := by
    rw [hk']; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hpB.1 1)
  have hp2_bd : 8 * (quasiPolyK I + 1) * (2 + 2) * (2 ^ quasiPolyK I + 1) ≤
      32 * (Nat.log 2 #I.1.2 + 2) * (quasiPolyB I + 1) := by
    rw [hk', show (2 : ℕ) + 2 = 4 by decide,
      show 8 * (Nat.log 2 #I.1.2 + 2) * 4 = 32 * (Nat.log 2 #I.1.2 + 2) by omega]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hpB.2.1 1)
  have hp3_bd : 8 * (quasiPolyK I + 1) * (#I.2.2 + 1 + 2) * ((#I.2.2 + 1) ^ quasiPolyK I + 1) ≤
      8 * (Nat.log 2 #I.1.2 + 2) * (#I.2.2 + 3) * (quasiPolyB I + 1) := by
    rw [hk']; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hpB.2.2 1)
  have hsumB :
      8 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + 3) * (quasiPolyB I + 1) +
        32 * (Nat.log 2 #I.1.2 + 2) * (quasiPolyB I + 1) +
        8 * (Nat.log 2 #I.1.2 + 2) * (#I.2.2 + 3) * (quasiPolyB I + 1) +
        14 * (quasiPolyB I + 1) ≤
      16 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 12) * (quasiPolyB I + 1) := by
    have ha : 8 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + 3) + 32 * (Nat.log 2 #I.1.2 + 2) +
        8 * (Nat.log 2 #I.1.2 + 2) * (#I.2.2 + 3) =
        8 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 10) := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    have hb : 8 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 10) + 14 ≤
        16 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 12) := by
      have h1 := Nat.mul_le_mul_right (I.1.1 + #I.2.2 + 10)
        (by omega : 8 * (Nat.log 2 #I.1.2 + 2) ≤ 16 * (Nat.log 2 #I.1.2 + 2))
      have h2 : 16 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 12) =
          16 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 10) +
            32 * (Nat.log 2 #I.1.2 + 2) := by simp only [Nat.mul_add]; omega
      omega
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ha]
    exact Nat.mul_le_mul_right _ hb
  have hpoly := hP0 (encodeTransHyp I).length
  have hP0_eq : P0.eval (encodeTransHyp I).length =
      prepKTM.time.eval (encodeTransHyp I).length +
        prepF1TM.time.eval (encodeTransHyp I).length +
        prepF2TM.time.eval (encodeTransHyp I).length +
        prepF3TM.time.eval (encodeTransHyp I).length +
        60 * (encodeTransHyp I).length + 300 := by simp [P0]
  have hid_t :
      (idComputableInPolyTime encodeTransHyp).time.eval (encodeTransHyp I).length = 1 := by
    simp [idComputableInPolyTime]
  simp only [length_encodeProdList, length_unaryUnit, hid_t] at *
  generalize 2 ^ quasiPolyK I = p2 at hB_eq hpB hp2_bd ⊢
  omega

private lemma quasiPolyB_le (I : TransHypInstance) :
    quasiPolyB I ≤
      3 * ((encodeTransHyp I).length + 2) ^ (Nat.log 2 (encodeTransHyp I).length + 1) := by
  have hlenI : I.1.1 ≤ (encodeTransHyp I).length ∧ #I.1.2 ≤ (encodeTransHyp I).length ∧
      #I.2.2 ≤ (encodeTransHyp I).length := by
    simp only [length_encodeTransHyp]; omega
  have hk_le : quasiPolyK I ≤ Nat.log 2 (encodeTransHyp I).length + 1 := by
    rw [quasiPolyK_def]; exact Nat.add_le_add_right (Nat.log_mono_right hlenI.2.1) 1
  have hb1 := (Nat.pow_le_pow_left (by omega : I.1.1 + 1 ≤ (encodeTransHyp I).length + 2)
    (quasiPolyK I)).trans (Nat.pow_le_pow_right (by omega) hk_le)
  have hb2 := (Nat.pow_le_pow_left (by omega : 2 ≤ (encodeTransHyp I).length + 2)
    (quasiPolyK I)).trans (Nat.pow_le_pow_right (by omega) hk_le)
  have hb3 := (Nat.pow_le_pow_left (by omega : #I.2.2 + 1 ≤ (encodeTransHyp I).length + 2)
    (quasiPolyK I)).trans (Nat.pow_le_pow_right (by omega) hk_le)
  rw [quasiPolyB_def]; omega

/-- Quasi-polynomial upper bound on the length of
`encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp (quasiPolyArgs I)` in terms
of `(encodeTransHyp I).length`. -/
theorem length_encode_quasiPolyArgs_le (I : TransHypInstance) :
    (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp
        (quasiPolyArgs I)).length ≤
      5 * ((encodeTransHyp I).length + 2) ^ (Nat.log 2 (encodeTransHyp I).length + 2) := by
  let len := (encodeTransHyp I).length
  have hlenI : #I.1.2 ≤ len := by simp only [len, length_encodeTransHyp]; omega
  have hk_le : quasiPolyK I ≤ Nat.log 2 len + 1 := by
    rw [quasiPolyK_def]; exact Nat.add_le_add_right (Nat.log_mono_right hlenI) 1
  have hk_len : quasiPolyK I ≤ (len + 2) ^ (Nat.log 2 len + 1) :=
    hk_le.trans ((by have := Nat.log_le_self 2 len; omega : Nat.log 2 len + 1 ≤ len + 2).trans
      (Nat.le_self_pow (Nat.succ_ne_zero _) (len + 2)))
  have hlen_pow : len ≤ (len + 2) ^ (Nat.log 2 len + 1) :=
    (by omega : len ≤ len + 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) (len + 2))
  have hpow_le : (len + 2) ^ (Nat.log 2 len + 1) ≤ (len + 2) ^ (Nat.log 2 len + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hB : quasiPolyB I ≤ 3 * (len + 2) ^ (Nat.log 2 len + 1) := quasiPolyB_le I
  simp only [quasiPolyArgs_def, length_encodeProdList, length_unaryUnit]
  change quasiPolyK I + quasiPolyB I + len ≤ 5 * (len + 2) ^ (Nat.log 2 len + 2)
  omega

/-- Pure encoding-length quasi-polynomial `ComputableInTime` bound for `quasiPolyArgs` on
`TransHypInstance`: `quasiPolyArgs` is computable in time
`C * (len + 2) ^ (D * (Nat.log 2 len + 2))`. -/
theorem computableInTime_quasiPolyArgs :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
      ComputableInTime encodeTransHyp
        (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp)
        (fun len ↦ C * (len + 2) ^ (D * (Nat.log 2 len + 2))) quasiPolyArgs := by
  obtain ⟨C₀, d₀, hM⟩ := M_prep_outputsInTime
  let D := max (d₀ + 1) 2
  let C := C₀ + 384 + 1
  refine ⟨C, D, by omega, by omega, computableInTime_iff.mpr
    ⟨⟨M_prep, fun len ↦ C * (len + 2) ^ (D * (Nat.log 2 len + 2)), fun I ↦ ?_⟩,
      fun _ ↦ le_rfl⟩⟩
  refine (Classical.choice (hM I)).mono ?_
  let len := (encodeTransHyp I).length
  have hlenI : I.1.1 ≤ len ∧ #I.1.2 ≤ len ∧ #I.2.2 ≤ len := by
    simp only [len, length_encodeTransHyp]; omega
  have hlog2_le : Nat.log 2 #I.1.2 + 2 ≤ len + 2 :=
    Nat.add_le_add_right ((Nat.log_mono_right hlenI.2.1).trans (Nat.log_le_self 2 len)) 2
  have h12_le : I.1.1 + #I.2.2 + 12 ≤ 6 * (len + 2) := by omega
  have hB1_le : quasiPolyB I + 1 ≤ 4 * (len + 2) ^ (Nat.log 2 len + 1) := by
    have hB : quasiPolyB I ≤ 3 * (len + 2) ^ (Nat.log 2 len + 1) := quasiPolyB_le I
    have : 1 ≤ (len + 2) ^ (Nat.log 2 len + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hterm2 :
      16 * (Nat.log 2 #I.1.2 + 2) * (I.1.1 + #I.2.2 + 12) * (quasiPolyB I + 1) ≤
        384 * (len + 2) ^ (D * (Nat.log 2 len + 2)) := by
    have hmul := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hlog2_le) h12_le) hB1_le
    have heq : 16 * (len + 2) * (6 * (len + 2)) * (4 * (len + 2) ^ (Nat.log 2 len + 1)) =
        384 * (len + 2) ^ (Nat.log 2 len + 3) := by
      calc 16 * (len + 2) * (6 * (len + 2)) * (4 * (len + 2) ^ (Nat.log 2 len + 1))
        _ = (16 * 6 * 4) * ((len + 2) ^ (Nat.log 2 len + 1) * ((len + 2) * (len + 2))) := by
            ac_rfl
        _ = 384 * (len + 2) ^ (Nat.log 2 len + 3) := by
            rw [show (16 * 6 * 4 : ℕ) = 384 by decide,
              show Nat.log 2 len + 3 = (Nat.log 2 len + 1) + 2 by omega,
              pow_add _ (Nat.log 2 len + 1) 2, pow_two]
    have hexp : Nat.log 2 len + 3 ≤ D * (Nat.log 2 len + 2) := by
      have h2 : 2 * (Nat.log 2 len + 2) ≤ D * (Nat.log 2 len + 2) :=
        Nat.mul_le_mul_right _ (le_max_right (d₀ + 1) 2)
      rw [Nat.mul_add] at h2
      omega
    exact hmul.trans (heq.le.trans
      (Nat.mul_le_mul_left 384 (Nat.pow_le_pow_right (by omega) hexp)))
  have hterm1 : C₀ * (len + 2) ^ d₀ ≤ C₀ * (len + 2) ^ (D * (Nat.log 2 len + 2)) := by
    have hexp : d₀ ≤ D * (Nat.log 2 len + 2) := by
      have h2 : (d₀ + 1) * (Nat.log 2 len + 2) ≤ D * (Nat.log 2 len + 2) :=
        Nat.mul_le_mul_right _ (le_max_left (d₀ + 1) 2)
      have h3 : d₀ + 1 ≤ (d₀ + 1) * (Nat.log 2 len + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by omega) hexp)
  have hC : C₀ * (len + 2) ^ (D * (Nat.log 2 len + 2)) +
      384 * (len + 2) ^ (D * (Nat.log 2 len + 2)) ≤
      C * (len + 2) ^ (D * (Nat.log 2 len + 2)) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.add_le_add hterm1 hterm2).trans hC

end Papers.arxiv_2407_00694
