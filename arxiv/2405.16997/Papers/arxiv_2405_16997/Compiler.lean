module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.PartrecCode
public import Papers.arxiv_2405_16997.ShiftStmt
import Mathlib.Order.Interval.Finset.Nat
import PaperLib.Computability.TuringDegree.CofiniteDomain
import CslibFrontier.Foundations.Computability.ComputablePred
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.FiniteDomain
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Hierarchy.Totality

/-!
# Turing Completeness of IMP, Quines, and Index Set Completeness

This module establishes the Turing completeness of the imperative target language `IMP`,
constructs infinitely many `IMP` quines (Section 5, `5completeness.tex`), and classifies the
canonical `IMP` index sets (`COF_IMP`, `FIN_IMP`, `TOT_IMP`, `HALT_IMP`) in the arithmetical
hierarchy (`2prelim.tex`, `5completeness.tex`, `6variants.tex`).

## Main definitions

* `Papers.arxiv_2405_16997.compile`: primitive-recursive compiler `Nat.Partrec.Code → Stmt`.
* `Papers.arxiv_2405_16997.IsQuine`: self-reproducing `IMP` programs outputting their own
  encoding on every input state.
* `Papers.arxiv_2405_16997.ImpHalts`, `COF_IMP`, `FIN_IMP`, `TOT_IMP`, `HALT_IMP`: halting
  and index-set problems for `IMP`.

## Main results

* `Papers.arxiv_2405_16997.compile_correct`, `compile_halts_iff`, `primrec_compile`.
* `Papers.arxiv_2405_16997.exists_quine_ge`: existence of arbitrarily large `IMP` quines.
* `Papers.arxiv_2405_16997.sigmaComplete_three_cof_imp`, `sigmaComplete_two_fin_imp`,
  `piComplete_two_tot_imp`, `sigmaComplete_one_halt_imp`.
-/

public section

open Encodable Denumerable PaperLib.Computability TauCeti.ArithmeticalHierarchy

namespace Papers.arxiv_2405_16997

/-! ### Primitive-recursive compiler from `Nat.Partrec.Code` to `IMP` -/

/-- Compile a `Nat.Partrec.Code` program to an `IMP` statement with input and output in
variable `0` (and scratch variables `≥ 1`). -/
def compile : Nat.Partrec.Code → Stmt
  | .zero => .assign 0 .zero
  | .succ => .assign 0 (.add (.var 0) .one)
  | .left => .seq (stmtUnpair 0 1 2 3) (.assign 0 (.var 1))
  | .right => .seq (stmtUnpair 0 1 2 3) (.assign 0 (.var 2))
  | .pair cf cg =>
    .seq (.assign 1 (.var 0)) <|
    .seq (.assign 2 (.var 1)) <|
    .seq (shiftStmt 2 (compile cf)) <|
    .seq (.assign 3 (.var 1)) <|
    .seq (shiftStmt 3 (compile cg)) <|
    stmtPair 2 3 0
  | .comp cf cg => .seq (compile cg) (compile cf)
  | .prec cf cg =>
    .seq (stmtUnpair 0 1 2 3) <|
    .seq (.assign 4 (.var 1)) <|
    .seq (shiftStmt 4 (compile cf)) <|
    .seq (.assign 3 .zero) <|
    .seq (.whileDo (.lt (.var 3) (.var 2))
      (.seq (stmtPair 3 4 5) <|
       .seq (stmtPair 1 5 6) <|
       .seq (shiftStmt 6 (compile cg)) <|
       .seq (.assign 4 (.var 6)) <|
       .assign 3 (.add (.var 3) .one))) <|
    .assign 0 (.var 4)
  | .rfind' cf =>
    .seq (stmtUnpair 0 1 2 3) <|
    .seq (.assign 3 .one) <|
    .seq (.whileDo (.eq (.var 3) .one)
      (.seq (stmtPair 1 2 4) <|
       .seq (shiftStmt 4 (compile cf)) <|
       .seq (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) <|
       .ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))) <|
    .assign 0 (.var 2)

/-- Correctness of `compile`: on any state `σ` with `σ.get 0 = (x : ℤ)`, `compile c` halts with
`var 0 = y` iff `y ∈ c.eval x`. -/
theorem compile_correct (c : Nat.Partrec.Code) :
    ∀ (σ : State) (x : ℕ), σ.get 0 = x →
      (∀ y : ℕ, y ∈ c.eval x → ∃ π, EvalStmt (compile c) σ π ∧ π.get 0 = y) ∧
      (∀ π, EvalStmt (compile c) σ π → ∃ y ∈ c.eval x, π.get 0 = y) := by
  induction c with
  | zero =>
    intro σ x _
    refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
    · simp only [Nat.Partrec.Code.eval, pure, PFun.pure, Part.mem_some_iff] at hy
      subst hy
      exact ⟨σ.set 0 0, EvalStmt.assign 0 .zero σ, by simp⟩
    · cases hπ
      exact ⟨0, by simp [Nat.Partrec.Code.eval, pure, PFun.pure], by simp⟩
  | succ =>
    intro σ x hσ
    refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
    · simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
      subst hy
      refine ⟨σ.set 0 ((x + 1 : ℕ) : ℤ), ?_, by simp⟩
      simpa [compile, hσ] using EvalStmt.assign 0 (.add (.var 0) .one) σ
    · cases hπ
      exact ⟨x + 1, by simp [Nat.Partrec.Code.eval], by simp [hσ]⟩
  | left =>
    intro σ x hσ
    have hunp := evalStmt_stmtUnpair (inVar := 0) (lVar := 1) (rVar := 2) (sVar := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hσ
    set τ := (((σ.set 3 (Nat.sqrt x : ℤ)).set 1 (x.unpair.1 : ℤ)).set 2 (x.unpair.2 : ℤ))
    have hτ1 : τ.get 1 = x.unpair.1 := by
      rw [State.get_set_ne _ (by decide), State.get_set_self]
    have hass : EvalStmt (.assign 0 (.var 1)) τ (τ.set 0 (x.unpair.1 : ℤ)) := by
      simpa [hτ1] using EvalStmt.assign 0 (.var 1) τ
    have hev : EvalStmt (compile .left) σ (τ.set 0 (x.unpair.1 : ℤ)) := EvalStmt.seq hunp hass
    refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
    · simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
      subst hy
      exact ⟨τ.set 0 (x.unpair.1 : ℤ), hev, by simp⟩
    · have hEq := evalStmt_deterministic hπ hev
      subst hEq
      exact ⟨x.unpair.1, by simp [Nat.Partrec.Code.eval], by simp⟩
  | right =>
    intro σ x hσ
    have hunp := evalStmt_stmtUnpair (inVar := 0) (lVar := 1) (rVar := 2) (sVar := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hσ
    set τ := (((σ.set 3 (Nat.sqrt x : ℤ)).set 1 (x.unpair.1 : ℤ)).set 2 (x.unpair.2 : ℤ))
    have hτ2 : τ.get 2 = x.unpair.2 := State.get_set_self _ _ _
    have hass : EvalStmt (.assign 0 (.var 2)) τ (τ.set 0 (x.unpair.2 : ℤ)) := by
      simpa [hτ2] using EvalStmt.assign 0 (.var 2) τ
    have hev : EvalStmt (compile .right) σ (τ.set 0 (x.unpair.2 : ℤ)) := EvalStmt.seq hunp hass
    refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
    · simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
      subst hy
      exact ⟨τ.set 0 (x.unpair.2 : ℤ), hev, by simp⟩
    · have hEq := evalStmt_deterministic hπ hev
      subst hEq
      exact ⟨x.unpair.2, by simp [Nat.Partrec.Code.eval], by simp⟩
  | pair cf cg ihf ihg =>
    intro σ x hσ
    set σ₁ := σ.set 1 (x : ℤ)
    have h1 : EvalStmt (.assign 1 (.var 0)) σ σ₁ := by
      simpa [hσ] using EvalStmt.assign 1 (.var 0) σ
    set σ₂ := σ₁.set 2 (x : ℤ)
    have h2 : EvalStmt (.assign 2 (.var 1)) σ₁ σ₂ := by
      simpa [σ₁] using EvalStmt.assign 2 (.var 1) σ₁
    have hσ₂_2 : (σ₂.dropVars 2).get 0 = x := by simp [σ₂]
    constructor
    · intro y hy
      simp only [Nat.Partrec.Code.eval, Seq.seq, Functor.map, Part.mem_bind_iff,
        Part.mem_map_iff] at hy
      obtain ⟨f_ab, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hy
      obtain ⟨τf, hτf, hτf0⟩ := (ihf (σ₂.dropVars 2) x hσ₂_2).1 a ha
      set σ₃ := State.splice 2 σ₂ τf
      have h3 : EvalStmt (shiftStmt 2 (compile cf)) σ₂ σ₃ :=
        (evalStmt_shiftStmt_iff 2).2 ⟨by simpa [σ₃] using hτf,
          fun v hv ↦ State.get_splice_lt hv σ₂ τf⟩
      have hσ₃_1 : σ₃.get 1 = x := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide)]; simp [σ₁]
      have hσ₃_2 : σ₃.get 2 = a := by
        rw [State.get_splice_ge (by decide)]; simpa using hτf0
      set σ₄ := σ₃.set 3 (x : ℤ)
      have h4 : EvalStmt (.assign 3 (.var 1)) σ₃ σ₄ := by
        simpa [hσ₃_1] using EvalStmt.assign 3 (.var 1) σ₃
      have hσ₄_3 : (σ₄.dropVars 3).get 0 = x := by simp [σ₄]
      obtain ⟨τg, hτg, hτg0⟩ := (ihg (σ₄.dropVars 3) x hσ₄_3).1 b hb
      set σ₅ := State.splice 3 σ₄ τg
      have h5 : EvalStmt (shiftStmt 3 (compile cg)) σ₄ σ₅ :=
        (evalStmt_shiftStmt_iff 3).2 ⟨by simpa [σ₅] using hτg,
          fun v hv ↦ State.get_splice_lt hv σ₄ τg⟩
      have hσ₅_2 : σ₅.get 2 = a := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide), hσ₃_2]
      have hσ₅_3 : σ₅.get 3 = b := by
        rw [State.get_splice_ge (by decide)]; simpa using hτg0
      have h6 := evalStmt_stmtPair (aVar := 2) (bVar := 3) (outVar := 0)
        (by decide) (by decide) hσ₅_2 hσ₅_3
      exact ⟨σ₅.set 0 (Nat.pair a b : ℤ),
        EvalStmt.seq h1 (EvalStmt.seq h2 (EvalStmt.seq h3
          (EvalStmt.seq h4 (EvalStmt.seq h5 h6)))), by simp⟩
    · intro π hπ
      cases hπ with
      | seq h1' hrest =>
        have e1 := evalStmt_deterministic h1' h1; subst e1
        cases hrest with
        | seq h2' hrest =>
          have e2 := evalStmt_deterministic h2' h2; subst e2
          cases hrest with
          | @seq _ _ _ τ₃ _ h3' hrest =>
            obtain ⟨hf, hpres3⟩ := (evalStmt_shiftStmt_iff 2).1 h3'
            obtain ⟨a, ha, ha0⟩ := (ihf (σ₂.dropVars 2) x hσ₂_2).2 _ hf
            cases hrest with
            | seq h4' hrest =>
              have hσ3_1 : τ₃.get 1 = (x : ℤ) := by
                rw [hpres3 1 (by decide), State.get_set_ne _ (by decide)]; simp [σ₁]
              have h4 := EvalStmt.assign 3 (.var 1) τ₃
              have e4 := evalStmt_deterministic h4' h4; subst e4
              have h4_val : evalAExp τ₃ (.var 1) = (x : ℤ) := by simpa using hσ3_1
              rw [h4_val] at hrest
              cases hrest with
              | @seq _ _ _ τ₅ _ h5' h6' =>
                obtain ⟨hg, hpres5⟩ := (evalStmt_shiftStmt_iff 3).1 h5'
                obtain ⟨b, hb, hb0⟩ := (ihg _ x (by simp)).2 _ hg
                have h5_2 : τ₅.get 2 = (a : ℤ) := by
                  rw [hpres5 2 (by decide), State.get_set_ne _ (by decide)]
                  simpa [State.get_dropVars] using ha0
                have h5_3 : τ₅.get 3 = (b : ℤ) := by simpa [State.get_dropVars] using hb0
                have h6 := evalStmt_stmtPair (aVar := 2) (bVar := 3) (outVar := 0)
                  (by decide) (by decide) h5_2 h5_3
                have e6 := evalStmt_deterministic h6' h6; subst e6
                refine ⟨Nat.pair a b, ?_, by simp⟩
                simp only [Nat.Partrec.Code.eval, Seq.seq, Functor.map, Part.mem_bind_iff,
                  Part.mem_map_iff]
                exact ⟨Nat.pair a, ⟨a, ha, rfl⟩, b, hb, rfl⟩
  | comp cf cg ihf ihg =>
    intro σ x hσ
    constructor
    · intro y hy
      have hy' : y ∈ Part.bind (cg.eval x) (fun z ↦ cf.eval z) := hy
      obtain ⟨z, hz, hyz⟩ := Part.mem_bind_iff.1 hy'
      obtain ⟨τ, hτ, hτ0⟩ := (ihg σ x hσ).1 z hz
      obtain ⟨π, hπ, hπ0⟩ := (ihf τ z hτ0).1 y hyz
      exact ⟨π, EvalStmt.seq hτ hπ, hπ0⟩
    · intro π hπ
      cases hπ with
      | seq h1 h2 =>
        obtain ⟨z, hz, hτ0⟩ := (ihg σ x hσ).2 _ h1
        obtain ⟨y, hy, hπ0⟩ := (ihf _ z hτ0).2 π h2
        refine ⟨y, ?_, hπ0⟩
        exact Part.mem_bind_iff.2 ⟨z, hz, hy⟩
  | prec cf cg ihf ihg =>
    intro σ x hσ
    set a := x.unpair.1
    set n := x.unpair.2
    have hunp := evalStmt_stmtUnpair (inVar := 0) (lVar := 1) (rVar := 2) (sVar := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hσ
    set σu := (((σ.set 3 (Nat.sqrt x : ℤ)).set 1 (a : ℤ)).set 2 (n : ℤ))
    have hσu_1 : σu.get 1 = a := by rw [State.get_set_ne _ (by decide), State.get_set_self]
    have hσu_2 : σu.get 2 = n := State.get_set_self _ _ _
    set σa := σu.set 4 (a : ℤ)
    have hset4 : EvalStmt (.assign 4 (.var 1)) σu σa := by
      simpa [hσu_1] using EvalStmt.assign 4 (.var 1) σu
    have hσa_4 : (σa.dropVars 4).get 0 = a := by simp [σa]
    let loopBody : Stmt :=
      .seq (stmtPair 3 4 5) <|
      .seq (stmtPair 1 5 6) <|
      .seq (shiftStmt 6 (compile cg)) <|
      .seq (.assign 4 (.var 6)) <|
      .assign 3 (.add (.var 3) .one)
    let loopStmt : Stmt := .whileDo (.lt (.var 3) (.var 2)) loopBody
    -- Helper: one step of `loopBody` computes `cg (pair a (pair i acc))`.
    have hbody_fwd : ∀ (τ : State) (i acc acc' : ℕ),
        τ.get 1 = a → τ.get 2 = n → τ.get 3 = i → τ.get 4 = acc →
        acc' ∈ cg.eval (Nat.pair a (Nat.pair i acc)) →
        ∃ τ', EvalStmt loopBody τ τ' ∧
          τ'.get 1 = a ∧ τ'.get 2 = n ∧ τ'.get 3 = (i + 1 : ℕ) ∧ τ'.get 4 = acc' := by
      intro τ i acc acc' h1 h2 h3 h4 hmem
      have hp1 := evalStmt_stmtPair (aVar := 3) (bVar := 4) (outVar := 5)
        (by decide) (by decide) h3 h4
      set τ1 := τ.set 5 (Nat.pair i acc : ℤ)
      have hτ1_1 : τ1.get 1 = a := by rw [State.get_set_ne _ (by decide), h1]
      have hτ1_5 : τ1.get 5 = Nat.pair i acc := State.get_set_self _ _ _
      have hp2 := evalStmt_stmtPair (aVar := 1) (bVar := 5) (outVar := 6)
        (by decide) (by decide) hτ1_1 hτ1_5
      set τ2 := τ1.set 6 (Nat.pair a (Nat.pair i acc) : ℤ)
      have hτ2_6 : (τ2.dropVars 6).get 0 = Nat.pair a (Nat.pair i acc) := by simp [τ2]
      obtain ⟨ρ, hρ, hρ0⟩ := (ihg (τ2.dropVars 6) (Nat.pair a (Nat.pair i acc)) hτ2_6).1 acc' hmem
      set τ3 := State.splice 6 τ2 ρ
      have hcg : EvalStmt (shiftStmt 6 (compile cg)) τ2 τ3 :=
        (evalStmt_shiftStmt_iff 6).2 ⟨by simpa [τ3] using hρ,
          fun v hv ↦ State.get_splice_lt hv τ2 ρ⟩
      have hτ3_1 : τ3.get 1 = a := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide), hτ1_1]
      have hτ3_2 : τ3.get 2 = n := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide),
          State.get_set_ne _ (by decide), h2]
      have hτ3_3 : τ3.get 3 = i := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide),
          State.get_set_ne _ (by decide), h3]
      have hτ3_6 : τ3.get 6 = acc' := by
        rw [State.get_splice_ge (by decide)]; simpa using hρ0
      set τ4 := τ3.set 4 (acc' : ℤ)
      have hset_acc : EvalStmt (.assign 4 (.var 6)) τ3 τ4 := by
        simpa [hτ3_6] using EvalStmt.assign 4 (.var 6) τ3
      set τ5 := τ4.set 3 ((i + 1 : ℕ) : ℤ)
      have hinc : EvalStmt (.assign 3 (.add (.var 3) .one)) τ4 τ5 := by
        have hτ4_3 : τ4.get 3 = i := by rw [State.get_set_ne _ (by decide), hτ3_3]
        have he : evalAExp τ4 (.add (.var 3) .one) = ((i + 1 : ℕ) : ℤ) := by
          simp [hτ4_3]
        rw [show τ5 = τ4.set 3 (evalAExp τ4 (.add (.var 3) .one)) by simp [τ5, he]]
        exact EvalStmt.assign 3 (.add (.var 3) .one) τ4
      refine ⟨τ5, EvalStmt.seq hp1 (EvalStmt.seq hp2 (EvalStmt.seq hcg
        (EvalStmt.seq hset_acc hinc))), ?_, ?_, ?_, ?_⟩
      · rw [State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), hτ3_1]
      · rw [State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), hτ3_2]
      · exact State.get_set_self _ _ _
      · rw [State.get_set_ne _ (by decide), State.get_set_self]
    have hbody_bwd : ∀ (τ τ' : State) (i acc : ℕ),
        τ.get 1 = a → τ.get 2 = n → τ.get 3 = i → τ.get 4 = acc →
        EvalStmt loopBody τ τ' →
        ∃ acc' ∈ cg.eval (Nat.pair a (Nat.pair i acc)),
          τ'.get 1 = a ∧ τ'.get 2 = n ∧ τ'.get 3 = (i + 1 : ℕ) ∧ τ'.get 4 = acc' := by
      intro τ τ' i acc h1 h2 h3 h4 hstep
      have hp1 := evalStmt_stmtPair (aVar := 3) (bVar := 4) (outVar := 5)
        (by decide) (by decide) h3 h4
      dsimp only [loopBody] at hstep
      cases hstep with
      | seq h1' hrest =>
        have e1 := evalStmt_deterministic h1' hp1; subst e1
        set τ1 := τ.set 5 (Nat.pair i acc : ℤ)
        have hτ1_1 : τ1.get 1 = a := by rw [State.get_set_ne _ (by decide), h1]
        have hτ1_5 : τ1.get 5 = Nat.pair i acc := State.get_set_self _ _ _
        have hp2 := evalStmt_stmtPair (aVar := 1) (bVar := 5) (outVar := 6)
          (by decide) (by decide) hτ1_1 hτ1_5
        cases hrest with
        | seq h2' hrest =>
          have e2 := evalStmt_deterministic h2' hp2; subst e2
          cases hrest with
          | @seq _ _ _ τcg _ hcg hrest =>
            obtain ⟨hcg_ev, hpres⟩ := (evalStmt_shiftStmt_iff 6).1 hcg
            obtain ⟨acc', hacc', hacc'0⟩ :=
              (ihg _ (Nat.pair a (Nat.pair i acc)) (by simp)).2 _ hcg_ev
            cases hrest with
            | seq hset_acc hinc =>
              cases hset_acc
              cases hinc
              have h6 : τcg.get 6 = (acc' : ℤ) := by simpa [State.get_dropVars] using hacc'0
              have h1' : τcg.get 1 = (a : ℤ) := by
                rw [hpres 1 (by decide), State.get_set_ne _ (by decide), hτ1_1]
              have h2' : τcg.get 2 = (n : ℤ) := by
                rw [hpres 2 (by decide), State.get_set_ne _ (by decide),
                  State.get_set_ne _ (by decide), h2]
              have h3' : τcg.get 3 = (i : ℤ) := by
                rw [hpres 3 (by decide), State.get_set_ne _ (by decide),
                  State.get_set_ne _ (by decide), h3]
              refine ⟨acc', hacc', ?_, ?_, ?_, ?_⟩
              · rw [State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), h1']
              · rw [State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), h2']
              · simp [State.get_set_ne _ (by decide : (3 : ℕ) ≠ 4), h3']
              · rw [State.get_set_ne _ (by decide), State.get_set_self]
                simpa using h6
    -- Define the partial recursive sequence `recVal k` for `prec cf cg`.
    let recVal : ℕ → Part ℕ := fun k ↦
      Nat.rec (motive := fun _ ↦ Part ℕ) (cf.eval a)
        (fun i IH ↦ IH.bind fun v ↦ cg.eval (Nat.pair a (Nat.pair i v))) k
    have hrec_eval : Nat.Partrec.Code.eval (.prec cf cg) x = recVal n := by
      simp [Nat.Partrec.Code.eval, Nat.unpaired, recVal, a, n, bind]
    constructor
    · intro y hy
      rw [hrec_eval] at hy
      -- Clean forward induction on `d = n - k`.
      have hloop_fwd : ∀ (d k : ℕ) (hk : k + d = n) (τ : State) (v : ℕ),
          τ.get 1 = a → τ.get 2 = n → τ.get 3 = k → τ.get 4 = v →
          (∀ w, w ∈ Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some v)
              (fun j IH ↦ IH.bind fun u ↦ cg.eval (Nat.pair a (Nat.pair (k + j) u))) d →
            ∃ ρ, EvalStmt loopStmt τ ρ ∧ ρ.get 4 = w) := by
        intro d
        induction d with
        | zero =>
          intro k hk τ v _ h2 h3 h4 w hw
          simp only [Nat.rec_zero, Part.mem_some_iff] at hw
          subst hw
          have hkn : k = n := by omega
          have hb : evalBExp τ (.lt (.var 3) (.var 2)) = false := by
            simp [h2, h3, hkn]
          exact ⟨τ, EvalStmt.whileFalse hb, h4⟩
        | succ d ih =>
          intro k hk τ v h1 h2 h3 h4 w hw
          -- Split `d + 1` iterations at the first step `k`!
          have hshift : ∀ m (u : ℕ),
              Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some u)
                (fun j IH ↦ IH.bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + j) z))) (m + 1) =
              (cg.eval (Nat.pair a (Nat.pair k u))).bind fun u₁ ↦
                Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some u₁)
                  (fun j IH ↦ IH.bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + 1 + j) z))) m := by
            intro m u
            induction m with
            | zero => simp
            | succ m ihm =>
              have hL : Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some u)
                  (fun j IH ↦ IH.bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + j) z)))
                  (m + 2) =
                (Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some u)
                  (fun j IH ↦ IH.bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + j) z)))
                  (m + 1)).bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + (m + 1)) z)) := rfl
              rw [hL, ihm, Part.bind_assoc]
              congr 1; funext u₁
              have hR : Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some u₁)
                  (fun j IH ↦ IH.bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + 1 + j) z)))
                  (m + 1) =
                (Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some u₁)
                  (fun j IH ↦ IH.bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + 1 + j) z)))
                  m).bind fun z ↦ cg.eval (Nat.pair a (Nat.pair (k + 1 + m) z)) := rfl
              rw [hR]
              congr 1; funext z
              have : k + (m + 1) = k + 1 + m := by omega
              rw [this]
          rw [hshift d v, Part.mem_bind_iff] at hw
          obtain ⟨v₁, hv₁, hw₁⟩ := hw
          have hb : evalBExp τ (.lt (.var 3) (.var 2)) = true := by
            simp only [evalBExp_lt, evalAExp_var, h2, h3, decide_eq_true_eq]
            omega
          obtain ⟨τ', hstep, h1', h2', h3', h4'⟩ := hbody_fwd τ k v v₁ h1 h2 h3 h4 hv₁
          obtain ⟨ρ, hρ, hρ4⟩ := ih (k + 1) (by omega) τ' v₁ h1' h2' h3' h4' w hw₁
          exact ⟨ρ, EvalStmt.whileTrue hb hstep hρ, hρ4⟩
      have hrec_split : ∀ m, recVal m =
          (cf.eval a).bind fun v₀ ↦
            Nat.rec (Part.some v₀)
              (fun j IH ↦ IH.bind fun u ↦ cg.eval (Nat.pair a (Nat.pair (0 + j) u))) m := by
        intro m
        induction m with
        | zero => simp [recVal]
        | succ m ihm =>
          change (recVal m).bind _ = _
          rw [ihm, Part.bind_assoc]
          congr 1; funext v₀; simp
      rw [hrec_split n, Part.mem_bind_iff] at hy
      obtain ⟨v₀, hv₀, hyn⟩ := hy
      obtain ⟨τf, hτf, hτf0⟩ := (ihf (σa.dropVars 4) a hσa_4).1 v₀ hv₀
      set σb := State.splice 4 σa τf
      have hcf : EvalStmt (shiftStmt 4 (compile cf)) σa σb :=
        (evalStmt_shiftStmt_iff 4).2 ⟨by simpa [σb] using hτf,
          fun v hv ↦ State.get_splice_lt hv σa τf⟩
      set σc := σb.set 3 0
      have hset3 : EvalStmt (.assign 3 .zero) σb σc := EvalStmt.assign 3 .zero σb
      have hσc_1 : σc.get 1 = a := by
        rw [State.get_set_ne _ (by decide), State.get_splice_lt (by decide),
          State.get_set_ne _ (by decide), hσu_1]
      have hσc_2 : σc.get 2 = n := by
        rw [State.get_set_ne _ (by decide), State.get_splice_lt (by decide),
          State.get_set_ne _ (by decide), hσu_2]
      have hσc_3 : σc.get 3 = (0 : ℕ) := State.get_set_self _ _ _
      have hσc_4 : σc.get 4 = v₀ := by
        rw [State.get_set_ne _ (by decide), State.get_splice_ge (by decide)]
        simpa using hτf0
      obtain ⟨ρ, hρ, hρ4⟩ := hloop_fwd n 0 (by omega) σc v₀ hσc_1 hσc_2 hσc_3 hσc_4 y hyn
      have hout : EvalStmt (.assign 0 (.var 4)) ρ (ρ.set 0 (y : ℤ)) := by
        simpa [hρ4] using EvalStmt.assign 0 (.var 4) ρ
      exact ⟨ρ.set 0 (y : ℤ),
        EvalStmt.seq hunp (EvalStmt.seq hset4 (EvalStmt.seq hcf
          (EvalStmt.seq hset3 (EvalStmt.seq hρ hout)))), by simp⟩
    · intro π hπ
      cases hπ with
      | seq h1 hrest =>
        have e1 := evalStmt_deterministic h1 hunp; subst e1
        cases hrest with
        | seq h2 hrest =>
          have e2 := evalStmt_deterministic h2 hset4; subst e2
          cases hrest with
          | @seq _ _ _ τcf _ hcf hrest =>
            obtain ⟨hcf_ev, hpres4⟩ := (evalStmt_shiftStmt_iff 4).1 hcf
            obtain ⟨v₀, hv₀, hv₀0⟩ := (ihf (σa.dropVars 4) a hσa_4).2 _ hcf_ev
            cases hrest with
            | seq hset3 hrest =>
              cases hset3
              cases hrest with
              | seq hloop hout =>
                cases hout
                have hloop_bwd : ∀ (τ ρ : State), EvalStmt loopStmt τ ρ →
                    ∀ (k : ℕ) (v : ℕ), k ≤ n →
                    τ.get 1 = a → τ.get 2 = n → τ.get 3 = k → τ.get 4 = v →
                    v ∈ recVal k →
                    ∃ y ∈ recVal n, ρ.get 4 = y := by
                  intro τ ρ hlp
                  generalize hw : loopStmt = w at hlp
                  dsimp only [loopStmt] at hw
                  induction hlp with
                  | assign _ _ _ => cases hw
                  | seq _ _ _ _ => cases hw
                  | ifTrue _ _ _ => cases hw
                  | ifFalse _ => cases hw
                  | whileFalse hb =>
                    intro k v hkn _ h2 h3 h4 hv
                    cases hw
                    simp only [evalBExp_lt, evalAExp_var, h2, h3, decide_eq_false_iff_not, not_lt]
                      at hb
                    have hEq : k = n := by omega
                    subst hEq
                    exact ⟨v, hv, h4⟩
                  | whileTrue hb hstep _ _ ih2 =>
                    intro k v hkn h1 h2 h3 h4 hv
                    cases hw
                    simp only [evalBExp_lt, evalAExp_var, h2, h3, decide_eq_true_eq] at hb
                    have hkn' : k + 1 ≤ n := by omega
                    obtain ⟨v₁, hv₁, h1', h2', h3', h4'⟩ := hbody_bwd _ _ k v h1 h2 h3 h4 hstep
                    have hv₁_mem : v₁ ∈ recVal (k + 1) := by
                      change v₁ ∈ (recVal k).bind fun u ↦ cg.eval (Nat.pair a (Nat.pair k u))
                      exact Part.mem_bind_iff.2 ⟨v, hv, hv₁⟩
                    exact ih2 rfl (k + 1) v₁ hkn' h1' h2' h3' h4' hv₁_mem
                have hc1 : (τcf.set 3 (evalAExp τcf .zero)).get 1 = (a : ℤ) := by
                  rw [State.get_set_ne _ (by decide), hpres4 1 (by decide),
                    State.get_set_ne _ (by decide), hσu_1]
                have hc2 : (τcf.set 3 (evalAExp τcf .zero)).get 2 = (n : ℤ) := by
                  rw [State.get_set_ne _ (by decide), hpres4 2 (by decide),
                    State.get_set_ne _ (by decide), hσu_2]
                have hc3 : (τcf.set 3 (evalAExp τcf .zero)).get 3 = ((0 : ℕ) : ℤ) := by
                  simp
                have hc4 : (τcf.set 3 (evalAExp τcf .zero)).get 4 = (v₀ : ℤ) := by
                  rw [State.get_set_ne _ (by decide)]
                  simpa [State.get_dropVars] using hv₀0
                obtain ⟨y, hy, hy4⟩ := hloop_bwd _ _ hloop 0 v₀ (Nat.zero_le n) hc1 hc2 hc3 hc4 hv₀
                refine ⟨y, hrec_eval.symm ▸ hy, ?_⟩
                simpa using hy4
  | rfind' cf ihf =>
    intro σ x hσ
    set a := x.unpair.1
    set m := x.unpair.2
    have hunp := evalStmt_stmtUnpair (inVar := 0) (lVar := 1) (rVar := 2) (sVar := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hσ
    set σu := (((σ.set 3 (Nat.sqrt x : ℤ)).set 1 (a : ℤ)).set 2 (m : ℤ))
    have hσu_1 : σu.get 1 = a := by rw [State.get_set_ne _ (by decide), State.get_set_self]
    have hσu_2 : σu.get 2 = m := State.get_set_self _ _ _
    set σf := σu.set 3 1
    have hset3 : EvalStmt (.assign 3 .one) σu σf := EvalStmt.assign 3 .one σu
    let loopBody : Stmt :=
      .seq (stmtPair 1 2 4) <|
      .seq (shiftStmt 4 (compile cf)) <|
      .seq (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) <|
      .ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one))
    let loopStmt : Stmt := .whileDo (.eq (.var 3) .one) loopBody
    have hbody_fwd : ∀ (τ : State) (k r : ℕ),
        τ.get 1 = a → τ.get 2 = k → τ.get 3 = 1 → r ∈ cf.eval (Nat.pair a k) →
        ∃ τ', EvalStmt loopBody τ τ' ∧
          τ'.get 1 = a ∧
          (r = 0 → τ'.get 2 = k ∧ τ'.get 3 = 0) ∧
          (r ≠ 0 → τ'.get 2 = (k + 1 : ℕ) ∧ τ'.get 3 = 1) := by
      intro τ k r h1 h2 h3 hr
      have hp := evalStmt_stmtPair (aVar := 1) (bVar := 2) (outVar := 4)
        (by decide) (by decide) h1 h2
      set τ1 := τ.set 4 (Nat.pair a k : ℤ)
      have hτ1_4 : (τ1.dropVars 4).get 0 = Nat.pair a k := by simp [τ1]
      obtain ⟨ρ, hρ, hρ0⟩ := (ihf (τ1.dropVars 4) (Nat.pair a k) hτ1_4).1 r hr
      set τ2 := State.splice 4 τ1 ρ
      have hcf : EvalStmt (shiftStmt 4 (compile cf)) τ1 τ2 :=
        (evalStmt_shiftStmt_iff 4).2 ⟨by simpa [τ2] using hρ,
          fun v hv ↦ State.get_splice_lt hv τ1 ρ⟩
      have hτ2_1 : τ2.get 1 = a := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide), h1]
      have hτ2_2 : τ2.get 2 = k := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide), h2]
      have hτ2_3 : τ2.get 3 = 1 := by
        rw [State.get_splice_lt (by decide), State.get_set_ne _ (by decide), h3]
      have hτ2_4 : τ2.get 4 = r := by
        rw [State.get_splice_ge (by decide)]; simpa using hρ0
      by_cases hr0 : r = 0
      · subst hr0
        have hb1 : evalBExp τ2 (.eq (.var 4) .zero) = true := by
          simp [hτ2_4]
        have hi1 : EvalStmt (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) τ2 (τ2.set 3 0) :=
          EvalStmt.ifTrue hb1 (EvalStmt.assign 3 .zero τ2)
        have hb2 : evalBExp (τ2.set 3 0) (.eq (.var 3) .one) = false := by
          simp
        have hi2 : EvalStmt (.ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))
            (τ2.set 3 0) (τ2.set 3 0) := EvalStmt.ifFalse hb2
        refine ⟨τ2.set 3 0, EvalStmt.seq hp (EvalStmt.seq hcf (EvalStmt.seq hi1 hi2)),
          by rw [State.get_set_ne _ (by decide), hτ2_1],
          fun _ ↦ ⟨by rw [State.get_set_ne _ (by decide), hτ2_2], by simp⟩,
          fun h ↦ absurd rfl h⟩
      · have hb1 : evalBExp τ2 (.eq (.var 4) .zero) = false := by
          simp [hτ2_4, hr0]
        have hi1 : EvalStmt (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) τ2 τ2 :=
          EvalStmt.ifFalse hb1
        have hb2 : evalBExp τ2 (.eq (.var 3) .one) = true := by
          simp [hτ2_3]
        have hi2 : EvalStmt (.ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))
            τ2 (τ2.set 2 ((k + 1 : ℕ) : ℤ)) := by
          have hass : EvalStmt (.assign 2 (.add (.var 2) .one)) τ2
              (τ2.set 2 ((k + 1 : ℕ) : ℤ)) := by
            simpa [hτ2_2] using EvalStmt.assign 2 (.add (.var 2) .one) τ2
          exact EvalStmt.ifTrue hb2 hass
        refine ⟨τ2.set 2 ((k + 1 : ℕ) : ℤ),
          EvalStmt.seq hp (EvalStmt.seq hcf (EvalStmt.seq hi1 hi2)),
          by rw [State.get_set_ne _ (by decide), hτ2_1],
          fun h ↦ absurd h hr0,
          fun _ ↦ ⟨by simp, by rw [State.get_set_ne _ (by decide), hτ2_3]⟩⟩
    have hbody_bwd : ∀ (τ τ' : State) (k : ℕ),
        τ.get 1 = a → τ.get 2 = k → τ.get 3 = 1 → EvalStmt loopBody τ τ' →
        ∃ r ∈ cf.eval (Nat.pair a k),
          τ'.get 1 = a ∧
          (r = 0 → τ'.get 2 = k ∧ τ'.get 3 = 0) ∧
          (r ≠ 0 → τ'.get 2 = (k + 1 : ℕ) ∧ τ'.get 3 = 1) := by
      intro τ τ' k h1 h2 h3 hstep
      have hp := evalStmt_stmtPair (aVar := 1) (bVar := 2) (outVar := 4)
        (by decide) (by decide) h1 h2
      dsimp only [loopBody] at hstep
      cases hstep with
      | seq h1' hrest =>
        have e1 := evalStmt_deterministic h1' hp; subst e1
        cases hrest with
        | seq hcf hrest =>
          obtain ⟨hcf_ev, hpres⟩ := (evalStmt_shiftStmt_iff 4).1 hcf
          obtain ⟨r, hr, hr0⟩ := (ihf _ (Nat.pair a k) (by simp)).2 _ hcf_ev
          obtain ⟨τ'', hstep'', ht''1, ht''0, ht''ne⟩ := hbody_fwd τ k r h1 h2 h3 hr
          have e_all := evalStmt_deterministic (EvalStmt.seq h1' (EvalStmt.seq hcf hrest)) hstep''
          subst e_all
          exact ⟨r, hr, ht''1, ht''0, ht''ne⟩
    constructor
    · intro y hy
      rw [Nat.Partrec.Code.eval, Nat.unpaired] at hy
      simp only [Part.mem_map_iff] at hy
      obtain ⟨d, hd_rfind, rfl⟩ := hy
      obtain ⟨hzero, hprev⟩ := Nat.mem_rfind.1 hd_rfind
      have hloop_fwd : ∀ j ≤ d, ∀ τ : State,
          τ.get 1 = a → τ.get 2 = ((m + j : ℕ) : ℤ) → τ.get 3 = 1 →
          ∃ ρ, EvalStmt loopStmt τ ρ ∧ ρ.get 2 = ((d + m : ℕ) : ℤ) := by
        intro j hj
        obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hj
        induction rem generalizing j with
        | zero =>
          intro τ h1 h2 h3
          have hjd : j = d := by omega
          have hm0 : (0 : ℕ) ∈ cf.eval (Nat.pair a (d + m)) := by
            have hzero' := hzero
            simp only [Functor.map, Part.mem_map_iff] at hzero'
            obtain ⟨r, hr, hr0⟩ := hzero'
            have : r = 0 := of_decide_eq_true hr0
            subst this; exact hr
          have hb : evalBExp τ (.eq (.var 3) .one) = true := by simp [h3]
          have h2' : τ.get 2 = ((d + m : ℕ) : ℤ) := by rw [hjd, add_comm] at h2; exact h2
          obtain ⟨τ', hstep, _, h0, _⟩ := hbody_fwd τ (d + m) 0 h1 h2' h3 hm0
          have hb' : evalBExp τ' (.eq (.var 3) .one) = false := by
            simp [(h0 rfl).2]
          exact ⟨τ', EvalStmt.whileTrue hb hstep (EvalStmt.whileFalse hb'), (h0 rfl).1⟩
        | succ rem ih =>
          intro τ h1 h2 h3
          have hlt : j < d := by omega
          have hprev' := hprev hlt
          simp only [Functor.map, Part.mem_map_iff] at hprev'
          obtain ⟨r, hr, hrne⟩ := hprev'
          have hr_ne0 : r ≠ 0 := of_decide_eq_false hrne
          have hb : evalBExp τ (.eq (.var 3) .one) = true := by simp [h3]
          have hr' : r ∈ cf.eval (Nat.pair a (m + j)) := by simpa [add_comm] using hr
          obtain ⟨τ', hstep, h1', _, hne⟩ := hbody_fwd τ (m + j) r h1 h2 h3 hr'
          have h2' : τ'.get 2 = ((m + (j + 1) : ℕ) : ℤ) := by
            have := (hne hr_ne0).1
            simpa [Nat.add_assoc] using this
          obtain ⟨ρ, hρ, hρ2⟩ := ih (j + 1) (by omega) (by omega) τ' h1' h2' (hne hr_ne0).2
          exact ⟨ρ, EvalStmt.whileTrue hb hstep hρ, hρ2⟩
      have hσf_1 : σf.get 1 = a := by rw [State.get_set_ne _ (by decide), hσu_1]
      have hσf_2 : σf.get 2 = ((m + 0 : ℕ) : ℤ) := by
        rw [State.get_set_ne _ (by decide), hσu_2]; simp
      have hσf_3 : σf.get 3 = 1 := State.get_set_self _ _ _
      obtain ⟨ρ, hρ, hρ2⟩ := hloop_fwd 0 (Nat.zero_le d) σf hσf_1 hσf_2 hσf_3
      have hout : EvalStmt (.assign 0 (.var 2)) ρ (ρ.set 0 ((d + m : ℕ) : ℤ)) := by
        simpa [hρ2] using EvalStmt.assign 0 (.var 2) ρ
      exact ⟨ρ.set 0 ((d + m : ℕ) : ℤ),
        EvalStmt.seq hunp (EvalStmt.seq hset3 (EvalStmt.seq hρ hout)), by simp [m]⟩
    · intro π hπ
      cases hπ with
      | seq h1 hrest =>
        have e1 := evalStmt_deterministic h1 hunp; subst e1
        cases hrest with
        | seq h2 hrest =>
          have e2 := evalStmt_deterministic h2 hset3; subst e2
          cases hrest with
          | seq hlp hout =>
            cases hout
            have hloop_bwd : ∀ (τ ρ : State), EvalStmt loopStmt τ ρ →
                ∀ k : ℕ, τ.get 1 = a → τ.get 2 = k → τ.get 3 = 1 →
                ∃ d : ℕ,
                  (0 : ℕ) ∈ cf.eval (Nat.pair a (d + k)) ∧
                  (∀ j < d, ∃ r ∈ cf.eval (Nat.pair a (j + k)), r ≠ 0) ∧
                  ρ.get 2 = ((d + k : ℕ) : ℤ) := by
              intro τ ρ hlp'
              generalize hw : loopStmt = w at hlp'
              dsimp only [loopStmt] at hw
              induction hlp' with
              | assign _ _ _ => cases hw
              | seq _ _ _ _ => cases hw
              | ifTrue _ _ _ => cases hw
              | ifFalse _ => cases hw
              | whileFalse hb =>
                intro k _ _ h3
                cases hw
                simp [h3] at hb
              | whileTrue hb hstep hrest _ ih2 =>
                intro k h1 h2 h3
                cases hw
                obtain ⟨r, hr, h1', h0, hne⟩ := hbody_bwd _ _ k h1 h2 h3 hstep
                by_cases hr0 : r = 0
                · subst hr0
                  have hrest_eq := evalStmt_deterministic hrest
                    (EvalStmt.whileFalse (by simp [(h0 rfl).2]))
                  subst hrest_eq
                  exact ⟨0, by simpa using hr, fun j hj ↦ absurd hj (Nat.not_lt_zero j),
                    by simpa using (h0 rfl).1⟩
                · obtain ⟨d', hd0, hdprev, hd2⟩ :=
                    ih2 rfl (k + 1) h1' (hne hr0).1 (hne hr0).2
                  refine ⟨d' + 1,
                    by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd0,
                    ?_, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd2⟩
                  intro j hj
                  cases j with
                  | zero => exact ⟨r, by simpa using hr, hr0⟩
                  | succ j' =>
                    obtain ⟨r', hr', hr'ne⟩ := hdprev j' (by omega)
                    exact ⟨r', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr',
                      hr'ne⟩
            have hσf_1 : σf.get 1 = a := by rw [State.get_set_ne _ (by decide), hσu_1]
            have hσf_2 : σf.get 2 = m := by rw [State.get_set_ne _ (by decide), hσu_2]
            have hσf_3 : σf.get 3 = 1 := State.get_set_self _ _ _
            obtain ⟨d, hd0, hdprev, hd2⟩ := hloop_bwd _ _ hlp m hσf_1 hσf_2 hσf_3
            refine ⟨d + m, ?_, by simpa using hd2⟩
            rw [Nat.Partrec.Code.eval, Nat.unpaired]
            simp only [Part.mem_map_iff, Functor.map]
            refine ⟨d, Nat.mem_rfind.2 ⟨?_, fun {j} hj ↦ ?_⟩, rfl⟩
            · simp only [Part.mem_map_iff]; exact ⟨0, hd0, by simp⟩
            · obtain ⟨r, hr, hrne⟩ := hdprev j hj
              simp only [Part.mem_map_iff]; exact ⟨r, hr, by simp [hrne]⟩

/-- Halting equivalence for `compile c` on `State.initNat x`. -/
theorem compile_halts_iff (c : Nat.Partrec.Code) (x : ℕ) :
    (∃ π, EvalStmt (compile c) (State.initNat x) π) ↔ (c.eval x).Dom := by
  have h0 : (State.initNat x).get 0 = (x : ℤ) := State.get_set_self _ _ _
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨y, hy, -⟩ := (compile_correct c (State.initNat x) x h0).2 π hπ
    exact Part.dom_iff_mem.2 ⟨y, hy⟩
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨π, hπ, -⟩ := (compile_correct c (State.initNat x) x h0).1 y hy
    exact ⟨π, hπ⟩

/-- Input-output equivalence for `compile c` on `State.initNat x`. -/
theorem compile_eval_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    (∃ π, EvalStmt (compile c) (State.initNat x) π ∧ π.get 0 = y) ↔ y ∈ c.eval x := by
  have h0 : (State.initNat x).get 0 = (x : ℤ) := State.get_set_self _ _ _
  constructor
  · rintro ⟨π, hπ, hπ0⟩
    obtain ⟨y', hy', hy'0⟩ := (compile_correct c (State.initNat x) x h0).2 π hπ
    have hEq : y = y' := by omega
    subst hEq; exact hy'
  · exact (compile_correct c (State.initNat x) x h0).1 y

/-- Primitive recursiveness of the compiler `compile : Nat.Partrec.Code → Stmt`. -/
theorem primrec_compile : Primrec compile := by
  have hpr : Primrec (fun a : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code ×
      Stmt × Stmt ↦
      Stmt.seq (.assign 1 (.var 0)) <| .seq (.assign 2 (.var 1)) <|
        .seq (shiftStmt 2 a.2.2.2.1) <| .seq (.assign 3 (.var 1)) <|
        .seq (shiftStmt 3 a.2.2.2.2) <| stmtPair 2 3 0) :=
    primrec_stmt_seq.comp (Primrec.const (Stmt.assign 1 (.var 0))) <|
    primrec_stmt_seq.comp (Primrec.const (Stmt.assign 2 (.var 1))) <|
    primrec_stmt_seq.comp
      (primrec_shiftStmt.comp (Primrec.const 2)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) <|
    primrec_stmt_seq.comp (Primrec.const (Stmt.assign 3 (.var 1))) <|
    primrec_stmt_seq.comp
      (primrec_shiftStmt.comp (Primrec.const 3)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) <|
    Primrec.const (stmtPair 2 3 0)
  have hco : Primrec (fun a : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code ×
      Stmt × Stmt ↦ Stmt.seq a.2.2.2.2 a.2.2.2.1) :=
    primrec_stmt_seq.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hpc : Primrec (fun a : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code ×
      Stmt × Stmt ↦
      Stmt.seq (stmtUnpair 0 1 2 3) <| .seq (.assign 4 (.var 1)) <|
        .seq (shiftStmt 4 a.2.2.2.1) <| .seq (.assign 3 .zero) <|
        .seq (.whileDo (.lt (.var 3) (.var 2))
          (.seq (stmtPair 3 4 5) <| .seq (stmtPair 1 5 6) <|
           .seq (shiftStmt 6 a.2.2.2.2) <| .seq (.assign 4 (.var 6)) <|
           .assign 3 (.add (.var 3) .one))) <| .assign 0 (.var 4)) :=
    primrec_stmt_seq.comp (Primrec.const (stmtUnpair 0 1 2 3)) <|
    primrec_stmt_seq.comp (Primrec.const (Stmt.assign 4 (.var 1))) <|
    primrec_stmt_seq.comp
      (primrec_shiftStmt.comp (Primrec.const 4)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) <|
    primrec_stmt_seq.comp (Primrec.const (Stmt.assign 3 .zero)) <|
    primrec_stmt_seq.comp
      (primrec_stmt_whileDo.comp (Primrec.const (BExp.lt (.var 3) (.var 2)))
        (primrec_stmt_seq.comp (Primrec.const (stmtPair 3 4 5)) <|
         primrec_stmt_seq.comp (Primrec.const (stmtPair 1 5 6)) <|
         primrec_stmt_seq.comp
           (primrec_shiftStmt.comp (Primrec.const 6)
             (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) <|
         primrec_stmt_seq.comp (Primrec.const (Stmt.assign 4 (.var 6))) <|
         Primrec.const (Stmt.assign 3 (.add (.var 3) .one)))) <|
    Primrec.const (Stmt.assign 0 (.var 4))
  have hrf : Primrec (fun a : Nat.Partrec.Code × Nat.Partrec.Code × Stmt ↦
      Stmt.seq (stmtUnpair 0 1 2 3) <| .seq (.assign 3 .one) <|
        .seq (.whileDo (.eq (.var 3) .one)
          (.seq (stmtPair 1 2 4) <| .seq (shiftStmt 4 a.2.2) <|
           .seq (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) <|
           .ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))) <|
        .assign 0 (.var 2)) :=
    primrec_stmt_seq.comp (Primrec.const (stmtUnpair 0 1 2 3)) <|
    primrec_stmt_seq.comp (Primrec.const (Stmt.assign 3 .one)) <|
    primrec_stmt_seq.comp
      (primrec_stmt_whileDo.comp (Primrec.const (BExp.eq (.var 3) .one))
        (primrec_stmt_seq.comp (Primrec.const (stmtPair 1 2 4)) <|
         primrec_stmt_seq.comp
           (primrec_shiftStmt.comp (Primrec.const 4) (Primrec.snd.comp Primrec.snd)) <|
         primrec_stmt_seq.comp
           (Primrec.const (Stmt.ifThen (.eq (.var 4) .zero) (.assign 3 .zero))) <|
         Primrec.const (Stmt.ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one))))) <|
    Primrec.const (Stmt.assign 0 (.var 2))
  have hrec := Nat.Partrec.Code.primrec_recOn
    (c := id) Primrec.id
    (z := fun _ ↦ compile .zero) (Primrec.const _)
    (s := fun _ ↦ compile .succ) (Primrec.const _)
    (l := fun _ ↦ compile .left) (Primrec.const _)
    (r := fun _ ↦ compile .right) (Primrec.const _)
    (pr := fun _ _ _ sf sg ↦
      Stmt.seq (.assign 1 (.var 0)) <| .seq (.assign 2 (.var 1)) <|
        .seq (shiftStmt 2 sf) <| .seq (.assign 3 (.var 1)) <|
        .seq (shiftStmt 3 sg) <| stmtPair 2 3 0) hpr
    (co := fun _ _ _ sf sg ↦ Stmt.seq sg sf) hco
    (pc := fun _ _ _ sf sg ↦
      Stmt.seq (stmtUnpair 0 1 2 3) <| .seq (.assign 4 (.var 1)) <|
        .seq (shiftStmt 4 sf) <| .seq (.assign 3 .zero) <|
        .seq (.whileDo (.lt (.var 3) (.var 2))
          (.seq (stmtPair 3 4 5) <| .seq (stmtPair 1 5 6) <|
           .seq (shiftStmt 6 sg) <| .seq (.assign 4 (.var 6)) <|
           .assign 3 (.add (.var 3) .one))) <| .assign 0 (.var 4)) hpc
    (rf := fun _ _ sf ↦
      Stmt.seq (stmtUnpair 0 1 2 3) <| .seq (.assign 3 .one) <|
        .seq (.whileDo (.eq (.var 3) .one)
          (.seq (stmtPair 1 2 4) <| .seq (shiftStmt 4 sf) <|
           .seq (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) <|
           .ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))) <|
        .assign 0 (.var 2)) hrf
  refine hrec.of_eq fun c ↦ ?_
  dsimp only [id]
  induction c with
  | zero | succ | left | right => rfl
  | pair cf cg ihf ihg => dsimp only; rw [ihf, ihg]; rfl
  | comp cf cg ihf ihg => dsimp only; rw [ihf, ihg]; rfl
  | prec cf cg ihf ihg => dsimp only; rw [ihf, ihg]; rfl
  | rfind' cf ihf => dsimp only; rw [ihf]; rfl

/-! ### Padding and infinitely many IMP quines (`5completeness.tex`) -/

/-- Pad a statement with `k` trailing no-op statements. -/
def padStmt : ℕ → Stmt → Stmt
  | 0, s => s
  | k + 1, s => .seq (padStmt k s) Stmt.noop

/-- Padding preserves operational semantics identically. -/
theorem evalStmt_padStmt_iff (k : ℕ) (s : Stmt) (σ π : State) :
    EvalStmt (padStmt k s) σ π ↔ EvalStmt s σ π := by
  induction k generalizing π with
  | zero => rfl
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | seq h1 h2 =>
        have hEq := evalStmt_deterministic h2 (evalStmt_noop _)
        subst hEq
        exact (ih _).1 h1
    · intro h
      exact EvalStmt.seq ((ih π).2 h) (evalStmt_noop π)

/-- Encoding grows by at least `k` under `padStmt k`. -/
theorem le_encode_padStmt (k : ℕ) (s : Stmt) : k ≤ encode (padStmt k s) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hgt : encode (padStmt k s) < encode (padStmt (k + 1) s) := by
      change encodeStmt (padStmt k s) <
        4 * Nat.pair (encodeStmt (padStmt k s)) (encodeStmt Stmt.noop) + 1
      have hle : encodeStmt (padStmt k s) ≤
          Nat.pair (encodeStmt (padStmt k s)) (encodeStmt Stmt.noop) :=
        Nat.left_le_pair _ _
      omega
    omega

/-- Primitive recursiveness of `padStmt`. -/
theorem primrec_padStmt : Primrec₂ padStmt := by
  have hstep : Primrec₂ (fun (_ : Stmt) (p : ℕ × Stmt) ↦ Stmt.seq p.2 Stmt.noop) :=
    primrec_stmt_seq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const Stmt.noop)
  exact ((Primrec.nat_rec Primrec.id hstep).comp Primrec.snd Primrec.fst).of_eq fun ⟨k, s⟩ ↦ by
    induction k with
    | zero => rfl
    | succ m ih => exact congrArg (fun t ↦ Stmt.seq t Stmt.noop) ih

/-- An `IMP` program `q` is a **quine** if on every input state `σ` it terminates and outputs
its own Gödel encoding `encode q` in variable `0` (`5completeness.tex`). -/
def IsQuine (q : Stmt) : Prop :=
  ∀ σ : State, ∃ π : State, EvalStmt q σ π ∧ π.get 0 = encode q

/-- **Existence of arbitrarily large `IMP` quines** (`5completeness.tex`): via Kleene's
recursion theorem (`Nat.Partrec.Code.fixed_point`) and no-op padding, there exist quines with
arbitrarily large Gödel number `encode q ≥ m`. -/
theorem exists_quine_ge (m : ℕ) : ∃ q : Stmt, IsQuine q ∧ m ≤ encode q := by
  let wrap : Nat.Partrec.Code → Stmt := fun c ↦ padStmt m (.seq (.assign 0 .zero) (compile c))
  have hwrap : Primrec wrap :=
    primrec_padStmt.comp (Primrec.const m)
      (primrec_stmt_seq.comp (Primrec.const (Stmt.assign 0 .zero)) primrec_compile)
  let F : Nat.Partrec.Code → Nat.Partrec.Code := fun c ↦ Nat.Partrec.Code.const (encode (wrap c))
  have hF : Computable F :=
    (Nat.Partrec.Code.primrec_const.comp (Primrec.encode.comp hwrap)).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point hF
  refine ⟨wrap c, ?_, le_encode_padStmt m _⟩
  intro σ
  have h0 : (σ.set 0 0).get 0 = ((0 : ℕ) : ℤ) := State.get_set_self σ 0 0
  have hmem : encode (wrap c) ∈ c.eval 0 := by
    rw [← hc]
    simp [F, Nat.Partrec.Code.eval_const]
  obtain ⟨π, hπ, hπ0⟩ := (compile_correct c (σ.set 0 0) 0 h0).1 (encode (wrap c)) hmem
  refine ⟨π, (evalStmt_padStmt_iff m _ σ π).2 (EvalStmt.seq (EvalStmt.assign 0 .zero σ) hπ), hπ0⟩

/-! ### Canonical index sets for IMP (`def:COF`, `5completeness.tex`, `6variants.tex`) -/

/-- `IMP` halting relation on natural-number input `x` in variable `0`. -/
@[expose]
def ImpHalts (s : Stmt) (x : ℕ) : Prop :=
  ∃ π : State, EvalStmt s (State.initNat x) π

/-- The halting problem `HALT` for `IMP` (`2prelim.tex`). -/
@[expose]
def HALT_IMP : Problem (Stmt × ℕ) :=
  fun p ↦ ImpHalts p.1 p.2

/-- The totality problem `TOT` for `IMP` (`2prelim.tex`). -/
@[expose]
def TOT_IMP : Problem Stmt :=
  fun s ↦ ∀ x : ℕ, ImpHalts s x

/-- The finite-domain problem `FIN` for `IMP` (`6variants.tex`). -/
@[expose]
def FIN_IMP : Problem Stmt :=
  fun s ↦ {x : ℕ | ImpHalts s x}.Finite

/-- The cofinite-domain problem `COF` for `IMP` (`def:COF`, `5completeness.tex`). -/
@[expose]
def COF_IMP : Problem Stmt :=
  fun s ↦ {x : ℕ | ImpHalts s x}ᶜ.Finite

/-- Characterization of `ImpHalts`. -/
theorem impHalts_iff (s : Stmt) (x : ℕ) :
    ImpHalts s x ↔ ∃ π : State, EvalStmt s (State.initNat x) π := Iff.rfl

/-- Characterization of `TOT_IMP`. -/
theorem tot_imp_iff (s : Stmt) : TOT_IMP s ↔ ∀ x : ℕ, ImpHalts s x := Iff.rfl

/-- Characterization of `FIN_IMP`. -/
theorem fin_imp_iff (s : Stmt) : FIN_IMP s ↔ {x : ℕ | ImpHalts s x}.Finite := Iff.rfl

/-- Bounded-above characterization of `FIN_IMP`. -/
theorem fin_imp_iff_bddAbove (s : Stmt) :
    FIN_IMP s ↔ ∃ m : ℕ, ∀ x : ℕ, ImpHalts s x → x ≤ m := by
  rw [FIN_IMP, Set.finite_iff_bddAbove, bddAbove_def]
  rfl

/-- Characterization of `COF_IMP`. -/
theorem cof_imp_iff (s : Stmt) : COF_IMP s ↔ {x : ℕ | ImpHalts s x}ᶜ.Finite := Iff.rfl

/-- Bounded-above characterization of `COF_IMP`. -/
theorem cof_imp_iff_bddAbove (s : Stmt) :
    COF_IMP s ↔ ∃ m : ℕ, ∀ y : ℕ, ¬ImpHalts s y → y ≤ m := by
  rw [COF_IMP, Set.finite_iff_bddAbove, bddAbove_def]
  rfl

/-- `ImpHalts` lies in $\Sigma_1^0$ (is recursively enumerable). -/
theorem inSigma_one_halt_imp : InSigma 1 HALT_IMP := by
  refine isSigma_one_iff.2 ⟨fun p : (Stmt × ℕ) × ℕ ↦
      (execStmt p.2 p.1.1 (State.initNat p.1.2)).isSome, ?_, ?_⟩
  · have hprim : Primrec (fun p : (Stmt × ℕ) × ℕ ↦
        (execStmt p.2 p.1.1 (State.initNat p.1.2)).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_execStmt.comp
          (Primrec.snd.pair ((Primrec.fst.comp Primrec.fst).pair
            (primrec_state_initNat.comp (Primrec.snd.comp Primrec.fst))))
    exact hprim.computableIn
  · intro ⟨s, x⟩
    simp only [HALT_IMP, ImpHalts, evalStmt_iff_exists_execStmt, Option.isSome_iff_exists]
    exact ⟨fun ⟨π, k, hk⟩ ↦ ⟨k, π, hk⟩, fun ⟨k, π, hk⟩ ↦ ⟨π, k, hk⟩⟩

/-- `HALT_IMP` is $\Sigma_1^0$-complete (`2prelim.tex`). -/
theorem sigmaComplete_one_halt_imp : SigmaComplete 1 HALT_IMP := by
  refine ⟨inSigma_one_halt_imp, fun Q hQ ↦ ?_⟩
  have hre : REPred Q := isSigma_one_empty_iff_rePred.1 hQ
  obtain ⟨cf, hcf⟩ := _root_.rePred_iff_exists_code.1 hre
  refine ⟨fun x ↦ (compile cf, x),
    (primrec_compile.comp (Primrec.const cf)).to_comp.pair Computable.id, fun x ↦ ?_⟩
  simp only [HALT_IMP, ImpHalts, compile_halts_iff, hcf, encode_nat]

/-- Helper: universal halting of single-oracle codes at `∅` admits an ordinary
`Nat.Partrec.Code`. -/
private theorem exists_code_single_eval_empty :
    ∃ cu : Nat.Partrec.Code, ∀ a b : ℕ,
      (TauCeti.Oracle.Single.Code.eval (∅ : Set ℕ).oracle (ofNat _ a) b).Dom ↔
        (cu.eval (Nat.pair a b)).Dom := by
  have hsig : IsSigma ∅ 1 (fun a : ℕ × ℕ ↦
      (TauCeti.Oracle.Single.Code.eval (∅ : Set ℕ).oracle (ofNat _ a.1) a.2).Dom) := by
    refine ((isSigma_one_dom_eval TauCeti.Oracle.Single.Code.universal).preimage
        (Primrec₂.natPair.comp Primrec.fst Primrec.snd).computableIn).of_eq fun a ↦ ?_
    rw [Set.oracle_eq_indicator, TauCeti.Oracle.Single.Code.eval_universal]
  obtain ⟨cu, hcu⟩ := _root_.rePred_iff_exists_code.1 (isSigma_one_empty_iff_rePred.1 hsig)
  exact ⟨cu, fun a b ↦ by simpa [encode_prod_val] using hcu (a, b)⟩

/-- `TOT_IMP` is $\Pi_2^0$-complete (`2prelim.tex`). -/
theorem piComplete_two_tot_imp : PiComplete 2 TOT_IMP := by
  constructor
  · exact isPi_succ_iff.2 ⟨HALT_IMP, inSigma_one_halt_imp, fun _ ↦ Iff.rfl⟩
  · intro Q hQ
    obtain ⟨f, hf, hiff⟩ := isPi_two_iff_manyOneReducible_totality.1 hQ
    obtain ⟨cu, hcu⟩ := exists_code_single_eval_empty
    let g : ℕ → Stmt := fun x ↦ compile (cu.curry (f x))
    have hg : Computable g :=
      primrec_compile.to_comp.comp
        (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cu) hf)
    refine ⟨g, hg, fun x ↦ ?_⟩
    rw [hiff x]
    dsimp only
    rw [mem_totality]
    simp only [TOT_IMP, ImpHalts, g, compile_halts_iff, Nat.Partrec.Code.eval_curry]
    exact forall_congr' fun y ↦ hcu (f x) y

/-- `FIN_IMP` is $\Sigma_2^0$-complete (`6variants.tex`). -/
theorem sigmaComplete_two_fin_imp : SigmaComplete 2 FIN_IMP := by
  constructor
  · have hpi1 : InPi 1 (fun p : Stmt × ℕ ↦ ∀ x ≥ p.2, ¬ImpHalts p.1 x) := by
      have hneg : InSigma 1 (fun p : Stmt × ℕ ↦ ∃ x, p.2 ≤ x ∧ ImpHalts p.1 x) := by
        have hle0 : InSigma 0 (fun p : (Stmt × ℕ) × ℕ ↦ p.1.2 ≤ p.2) :=
          isSigma_zero_iff.2 ⟨fun p : (Stmt × ℕ) × ℕ ↦ decide (p.1.2 ≤ p.2),
            (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.computableIn,
            fun _ ↦ decide_eq_true_iff⟩
        have hinner : InSigma 1 (fun p : (Stmt × ℕ) × ℕ ↦ p.1.2 ≤ p.2 ∧ ImpHalts p.1.1 p.2) :=
          hle0.one_of_zero.and
            (inSigma_one_halt_imp.preimage
              ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).computableIn)
        exact hinner.exists_nat
      exact (isPi_not_iff.2 hneg).of_eq fun p ↦ by simp
    refine isSigma_succ_iff.2 ⟨_, hpi1, fun s ↦ ?_⟩
    rw [FIN_IMP, Set.finite_iff_bddAbove, bddAbove_def]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b + 1, fun x hx hhalt ↦ ?_⟩
      have := hb x hhalt; omega
    · rintro ⟨m, hm⟩
      refine ⟨m, fun x hhalt ↦ ?_⟩
      by_contra hgt
      exact hm x (by omega) hhalt
  · intro Q hQ
    obtain ⟨f, hf, hiff⟩ := isSigma_two_iff_manyOneReducible_finiteDomain.1 hQ
    obtain ⟨cu, hcu⟩ := exists_code_single_eval_empty
    let g : ℕ → Stmt := fun x ↦ compile (cu.curry (f x))
    have hg : Computable g :=
      primrec_compile.to_comp.comp
        (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cu) hf)
    refine ⟨g, hg, fun x ↦ ?_⟩
    rw [hiff x]
    dsimp only
    rw [mem_finiteDomain]
    have hset : {y : ℕ | (TauCeti.Oracle.Single.Code.eval (∅ : Set ℕ).oracle
        (ofNat _ (f x)) y).Dom} = {y : ℕ | ImpHalts (g x) y} := by
      ext y
      simp only [Set.mem_ofPred_eq, ImpHalts, g, compile_halts_iff, Nat.Partrec.Code.eval_curry]
      exact hcu (f x) y
    rw [FIN_IMP, ← hset]

/-- **`COF` for `IMP` is $\Sigma_3^0$-complete** (`def:COF`, Lemma in `5completeness.tex`). -/
theorem sigmaComplete_three_cof_imp : SigmaComplete 3 COF_IMP := by
  constructor
  · have hpi2 : InPi 2 (fun p : Stmt × ℕ ↦ ∀ x, x < p.2 ∨ ImpHalts p.1 x) := by
      have hlt0 : InSigma 0 (fun p : (Stmt × ℕ) × ℕ ↦ p.2 < p.1.2) :=
        isSigma_zero_iff.2 ⟨fun p : (Stmt × ℕ) × ℕ ↦ decide (p.2 < p.1.2),
          (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.computableIn,
          fun _ ↦ decide_eq_true_iff⟩
      have hsig1 : InSigma 1 (fun p : (Stmt × ℕ) × ℕ ↦ p.2 < p.1.2 ∨ ImpHalts p.1.1 p.2) :=
        hlt0.one_of_zero.or
          (inSigma_one_halt_imp.preimage
            ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).computableIn)
      exact isPi_succ_iff.2 ⟨_, hsig1, fun _ ↦ Iff.rfl⟩
    refine isSigma_succ_iff.2 ⟨_, hpi2, fun s ↦ ?_⟩
    rw [COF_IMP, Set.finite_iff_bddAbove, bddAbove_def]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b + 1, fun x ↦ ?_⟩
      by_cases hx : x < b + 1
      · exact Or.inl hx
      · right
        by_contra hnhalt
        have := hb x hnhalt; omega
    · rintro ⟨m, hm⟩
      refine ⟨m, fun x hnhalt ↦ ?_⟩
      rcases hm x with hlt | hhalt
      · omega
      · exact absurd hhalt hnhalt
  · intro Q hQ
    obtain ⟨f, hf, hiff⟩ := isSigma_three_empty_iff_manyOneReducible_cofinite_dom_eval.1 hQ
    refine ⟨fun x ↦ compile (f x), primrec_compile.to_comp.comp hf, fun x ↦ ?_⟩
    rw [hiff x, COF_IMP]
    dsimp only
    have hset : {y : ℕ | ((f x).eval y).Dom} = {y : ℕ | ImpHalts (compile (f x)) y} := by
      ext y
      simp only [Set.mem_ofPred_eq, ImpHalts, compile_halts_iff]
    rw [hset]

end Papers.arxiv_2405_16997
