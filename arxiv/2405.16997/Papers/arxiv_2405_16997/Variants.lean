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

public import Papers.arxiv_2405_16997.Synthesis
import PaperLib.Computability.TuringDegree.PostTheorem
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Jump.Iterate
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RecursiveIn

/-!
# Computability of Program Synthesis Variants (Section 6)

This module formalizes the core Section 6 variants (`6variants.tex`) of Jinwoo Kim,
*"Program Synthesis is $\Sigma_3^0$-Complete"* (`arXiv:2405.16997`):
* Synthesis on finite examples (`cor:synth-fin`, `Eq:finite-synth`): $\Sigma_1^0$-completeness.
* Inductive synthesis and generalization (`cor:generalizability`): uncomputability of
  generalization, computability of generalization search relative to a $\Sigma_2^0$-complete
  ($\mathbf{0}''$) counterexample oracle, plus formalization-note disproof of the parenthetical
  "($\Sigma_2^0$-complete)" for the general decision problem `GEN` (which is $\Sigma_3^0$-complete)
  contrasted with loop-free `GEN_lf` (which is $\Sigma_2^0$-complete).
* Example `ex:suboptimal`: a loop-free synthesis problem realizable on every finite example set
  yet unrealizable on the full domain (causing CEGIS with a counterexample oracle to diverge).
* Synthesis for loop-free languages (`cor:synth-loop-free`): $\Sigma_2^0$-completeness, plus
  formalization-note disproof of `Eq:fin-sem-reduce` (`6variants.tex:284-296`) and the repaired
  pair-quantified reduction from `FIN_IMP`.
* Synthesis modulo partial correctness (`cor:synth-partial`): $\Sigma_2^0$-completeness over
  variable grammars (and vacuity on fixed `gImp`).

## Main definitions

* `Papers.arxiv_2405_16997.SYNTH_fin`, `SYNTH_fin_imp`: finite-domain synthesis.
* `Papers.arxiv_2405_16997.IsSolution`, `GEN`, `GEN_lf`: solutions and generalization decision
  problems.
* `Papers.arxiv_2405_16997.suboptimalSpec`: specification of Example `ex:suboptimal`.
* `Papers.arxiv_2405_16997.SYNTH_lf`, `eqFinSemReduce`: loop-free synthesis and the source
  formula `Eq:fin-sem-reduce`.
* `Papers.arxiv_2405_16997.RealizablePartial`, `SYNTH_part`: partial-correctness synthesis.

## Main results

* `Papers.arxiv_2405_16997.sigmaComplete_one_synth_fin`, `sigmaComplete_one_synth_fin_imp`
  (`cor:synth-fin`).
* `Papers.arxiv_2405_16997.no_computable_generalizer`,
  `exists_generalizer_recursiveIn_jump_two`, `sigmaComplete_three_gen`, `not_inSigma_two_gen`,
  `sigmaComplete_two_gen_lf` (`cor:generalizability`).
* `Papers.arxiv_2405_16997.ex_suboptimal_realizable_finite`, `ex_suboptimal_unrealizable`
  (`ex:suboptimal`).
* `Papers.arxiv_2405_16997.counterexample_eq_fin_sem_reduce`, `sigmaComplete_two_synth_lf`
  (`cor:synth-loop-free`).
* `Papers.arxiv_2405_16997.sigmaComplete_two_synth_part`, `synth_part_gImp_trivial`
  (`cor:synth-partial`).
-/

public section

open Encodable Denumerable PaperLib.Computability TauCeti.ArithmeticalHierarchy

namespace Papers.arxiv_2405_16997

/-! ### Helper: `Computable` for `List.all` -/

private theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Computable l) (hp : Computable₂ p) :
    Computable (fun a ↦ (l a).all (p a)) := by
  have heq : (fun a ↦ (l a).all (p a)) = fun a ↦ (l a).foldl (fun acc b ↦ acc && p a b) true := by
    funext a
    suffices ∀ (xs : List β) (init : Bool),
        xs.foldl (fun acc b ↦ acc && p a b) init = (init && xs.all (p a)) by
      simpa using (this (l a) true).symm
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, Bool.and_assoc]
  rw [heq]
  have hstep : Computable₂ (fun (a : α) (sb : Bool × β) ↦ sb.1 && p a sb.2) :=
    Primrec.and.to_comp.comp
      (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
  exact Computable.list_foldl hl (Computable.const true) hstep

/-! ### Corollary `cor:synth-fin`: Synthesis on finite examples is $\Sigma_1^0$-complete -/

/-- Synthesis over a finite list of input states (`cor:synth-fin`, `6variants.tex:47-52`). -/
@[expose]
def SYNTH_fin : Problem ((RTG × PrimSpec) × List State) :=
  fun p ↦ Realizable p.1.1 {σ | σ ∈ p.2} p.1.2

/-- Finite-example synthesis with grammar fixed to `gImp`. -/
@[expose]
def SYNTH_fin_imp : Problem (PrimSpec × List State) :=
  fun p ↦ Realizable gImp {σ | σ ∈ p.2} p.1

/-- **Equation `Eq:finite-synth` (`6variants.tex:60-68`)**: Realizability over a finite example
list `d` is equivalent to a single existential over `(f, ws)` verifying all examples in `d`. -/
theorem realizable_finite_iff_exists_witnesses (G : RTG) (d : List State) (φ : PrimSpec) :
    Realizable G {σ | σ ∈ d} φ ↔
      ∃ (f : Stmt) (ws : List (State × (ℕ × ℕ))),
        G.mem f ∧ ws.length = d.length ∧
        ∀ i (hi : i < d.length) (hwi : i < ws.length),
          let σ := d[i]'hi
          let w := ws[i]'hwi
          checkSemBeta f σ w.1 w.2.1 w.2.2 = true ∧ φ.holds σ f w.1 := by
  rw [realizable_iff_firstOrder_beta]
  constructor
  · rintro ⟨f, hG, hf⟩
    have hex : ∀ σ : State, σ ∈ d →
        ∃ w : State × (ℕ × ℕ), checkSemBeta f σ w.1 w.2.1 w.2.2 = true ∧ φ.holds σ f w.1 := by
      intro σ hσ
      obtain ⟨π, av, bv, hchk, hφ⟩ := hf σ hσ
      exact ⟨(π, av, bv), hchk, hφ⟩
    let ws := d.attach.map fun ⟨σ, hσ⟩ ↦ Classical.choose (hex σ hσ)
    refine ⟨f, ws, hG, by simp [ws], fun i hi _ ↦ ?_⟩
    simp only [ws, List.getElem_map, List.getElem_attach]
    exact Classical.choose_spec (hex (d[i]'hi) (List.getElem_mem hi))
  · rintro ⟨f, ws, hG, hlen, hspec⟩
    refine ⟨f, hG, fun σ hσ ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hσ
    have hwi : i < ws.length := by omega
    have h := hspec i hi hwi
    exact ⟨(ws[i]'hwi).1, (ws[i]'hwi).2.1, (ws[i]'hwi).2.2, h.1, h.2⟩

/-- `SYNTH_fin` lies in $\Sigma_1^0$ (`cor:synth-fin`). -/
theorem inSigma_one_synth_fin : InSigma 1 SYNTH_fin := by
  let check : (((RTG × PrimSpec) × List State) × ℕ) → Bool := fun p ↦
    let G := p.1.1.1
    let φ := p.1.1.2
    let d := p.1.2
    let f : Stmt := ofNat Stmt p.2.unpair.1
    let ws : List (State × (ℕ × ℕ)) := decodeList p.2.unpair.2
    G.memBool f && decide (ws.length = d.length) &&
      (List.range d.length).all fun i ↦
        let σ := (d[i]?).getD State.empty
        let w := (ws[i]?).getD (State.empty, (0, 0))
        checkSemBeta f σ w.1 w.2.1 w.2.2 && φ.evalBool σ f w.1
  have hcheck : Computable check := by
    have hG : Computable (fun p : ((RTG × PrimSpec) × List State) × ℕ ↦ p.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hφ : Computable (fun p : ((RTG × PrimSpec) × List State) × ℕ ↦ p.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hd : Computable (fun p : ((RTG × PrimSpec) × List State) × ℕ ↦ p.1.2) :=
      Computable.snd.comp Computable.fst
    have hf : Computable (fun p : ((RTG × PrimSpec) × List State) × ℕ ↦
        ofNat Stmt p.2.unpair.1) :=
      (Computable.ofNat (α := Stmt)).comp
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have hws : Computable (fun p : ((RTG × PrimSpec) × List State) × ℕ ↦
        decodeList (α := State × (ℕ × ℕ)) p.2.unpair.2) :=
      primrec_decodeList.to_comp.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.snd))
    have hmem := primrec_rtg_memBool.to_comp.comp hG hf
    have heqNat : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) :=
      (Primrec.eq.comp Primrec.fst Primrec.snd).decide
    have hlenEq := heqNat.to_comp.comp
      ((Primrec.list_length.to_comp.comp hws).pair (Primrec.list_length.to_comp.comp hd))
    have hrange := Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hd)
    have hitem : Computable₂ (fun (p : ((RTG × PrimSpec) × List State) × ℕ) (i : ℕ) ↦
        let σ := (p.1.2[i]?).getD State.empty
        let w := ((decodeList (α := State × (ℕ × ℕ)) p.2.unpair.2)[i]?).getD (State.empty, (0, 0))
        let f := ofNat Stmt p.2.unpair.1
        checkSemBeta f σ w.1 w.2.1 w.2.2 && p.1.1.2.evalBool σ f w.1) := by
      have hσ := Primrec.option_getD.to_comp.comp
        (Primrec.list_getElem?.to_comp.comp (hd.comp Computable.fst) Computable.snd)
        (Computable.const State.empty)
      have hw := Primrec.option_getD.to_comp.comp
        (Primrec.list_getElem?.to_comp.comp (hws.comp Computable.fst) Computable.snd)
        (Computable.const (State.empty, (0, 0)))
      have hf' : Computable (fun u : (((RTG × PrimSpec) × List State) × ℕ) × ℕ ↦
          ofNat Stmt u.1.2.unpair.1) := hf.comp Computable.fst
      have hφ' : Computable (fun u : (((RTG × PrimSpec) × List State) × ℕ) × ℕ ↦
          u.1.1.1.2) := hφ.comp Computable.fst
      have hsem := primrec_checkSemBeta.to_comp.comp
        (((hf'.pair hσ).pair (Computable.fst.comp hw)).pair (Computable.snd.comp hw))
      have hspec := computable_primSpec_evalBool.comp
        ((hφ'.pair hσ).pair (hf'.pair (Computable.fst.comp hw)))
      exact Primrec.and.to_comp.comp hsem hspec
    have hall := computable_list_all hrange hitem
    exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hmem hlenEq) hall
  refine isSigma_one_iff.2 ⟨check, computableIn_empty_iff.2 hcheck, fun ⟨⟨G, φ⟩, d⟩ ↦ ?_⟩
  rw [SYNTH_fin, realizable_finite_iff_exists_witnesses]
  constructor
  · rintro ⟨f, ws, hG, hlen, hspec⟩
    refine ⟨Nat.pair (encode f) (encode ws), ?_⟩
    simp only [check, Nat.unpair_pair, ofNat_encode, decodeList_encode, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hG, hlen⟩, fun i hi ↦ ?_⟩
    have hwi : i < ws.length := hlen.symm ▸ hi
    have h := hspec i hi hwi
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hwi,
      Option.getD_some, h.1, PrimSpec.evalBool_eq_true_iff, h.2, and_self]
  · rintro ⟨code, hcode⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      at hcode
    refine ⟨ofNat Stmt code.unpair.1, decodeList code.unpair.2, hcode.1.1, hcode.1.2,
      fun i hi hwi ↦ ?_⟩
    have h := hcode.2 i hi
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hwi,
      Option.getD_some, PrimSpec.evalBool_eq_true_iff] at h
    exact h

/-- Helper primitive-recursive predicate for reducing `HALT_IMP` to finite-example synthesis:
checks whether `g` halts on `State.initNat x` within `(π.get 0).toNat` fuel steps. -/
private def haltFinSpecPred (gx : Stmt × ℕ) (p : State × (Stmt × State)) : Bool :=
  let π := p.2.2
  (execStmt (π.get 0).toNat gx.1 (State.initNat gx.2)).isSome

private theorem primrec_haltFinSpecPred : Primrec₂ haltFinSpecPred := by
  have hg : Primrec (fun u : (Stmt × ℕ) × (State × (Stmt × State)) ↦ u.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun u : (Stmt × ℕ) × (State × (Stmt × State)) ↦ u.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hπ : Primrec (fun u : (Stmt × ℕ) × (State × (Stmt × State)) ↦ u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ht := primrec_int_toNat.comp (primrec_state_get.comp hπ (Primrec.const 0))
  exact Primrec.option_isSome.comp
    (primrec_execStmt.comp (ht.pair (hg.pair (primrec_state_initNat.comp hx))))

/-- **Reduction `HALT_IMP ≤ₘ SYNTH_fin_imp` (`cor:synth-fin`)**. -/
theorem manyOneReducible_halt_synth_fin_imp : ManyOneReducible HALT_IMP SYNTH_fin_imp := by
  obtain ⟨F, hF_prim, hF_spec⟩ := PrimCode.exists_primrec_family primrec_haltFinSpecPred
  refine ⟨fun gx ↦ (⟨F gx⟩, [State.initNat gx.2]),
    (primrec_primSpec_mk.comp hF_prim).to_comp.pair
      (Primrec.list_cons.comp (primrec_state_initNat.comp Primrec.snd) (Primrec.const [])).to_comp,
    fun ⟨g, x⟩ ↦ ?_⟩
  have hholds : ∀ σ f π, (⟨F (g, x)⟩ : PrimSpec).holds σ f π ↔
      (execStmt (π.get 0).toNat g (State.initNat x)).isSome = true := by
    intro σ f π
    simpa [PrimSpec.holds_iff, haltFinSpecPred, encode_prod_val] using hF_spec (g, x) (σ, f, π)
  constructor
  · rintro ⟨πg, hπg⟩
    obtain ⟨t, ht⟩ := evalStmt_iff_exists_execStmt.1 hπg
    let f : Stmt := .assign 0 (AExp.ofNat t)
    refine ⟨f, mem_gImp f, fun σ hσ ↦ ?_⟩
    refine ⟨σ.set 0 (t : ℤ), ?_, ?_⟩
    · simpa [f, evalAExp_ofNat] using EvalStmt.assign 0 (AExp.ofNat t) σ
    · rw [hholds]
      simp [ht]
  · rintro ⟨f, -, hf⟩
    obtain ⟨π, -, hφ⟩ := hf (State.initNat x) (by simp)
    rw [hholds] at hφ
    obtain ⟨πg, hπg⟩ := Option.isSome_iff_exists.1 hφ
    exact ⟨πg, evalStmt_iff_exists_execStmt.2 ⟨_, hπg⟩⟩

/-- **Corollary `cor:synth-fin` (fixed `gImp`, `6variants.tex:47-52`)**: `SYNTH_fin_imp` is
$\Sigma_1^0$-complete. -/
theorem sigmaComplete_one_synth_fin_imp : SigmaComplete 1 SYNTH_fin_imp := by
  refine ⟨inSigma_one_synth_fin.preimage
    ((((Computable.const gImp).pair Computable.fst).pair Computable.snd)
      |> computableIn_empty_iff.2), fun Q hQ ↦ ?_⟩
  exact (sigmaComplete_one_halt_imp.2 Q hQ).trans manyOneReducible_halt_synth_fin_imp

/-- **Corollary `cor:synth-fin` (general grammars, `6variants.tex:47-52`)**: `SYNTH_fin` is
$\Sigma_1^0$-complete. -/
theorem sigmaComplete_one_synth_fin : SigmaComplete 1 SYNTH_fin := by
  refine ⟨inSigma_one_synth_fin, fun Q hQ ↦ ?_⟩
  have hred : ManyOneReducible SYNTH_fin_imp SYNTH_fin :=
    ⟨fun p ↦ ((gImp, p.1), p.2),
      ((Computable.const gImp).pair Computable.fst).pair Computable.snd, fun _ ↦ Iff.rfl⟩
  exact (sigmaComplete_one_synth_fin_imp.2 Q hQ).trans hred

/-! ### Corollary `cor:generalizability`: Inductive synthesis and generalization -/

/-- `f` is a valid solution to synthesis problem `(G, D, φ)`. -/
@[expose]
def IsSolution (G : RTG) (D : Set State) (φ : PrimSpec) (f : Stmt) : Prop :=
  G.mem f ∧ ∀ σ ∈ D, ∃ π : State, EvalStmt f σ π ∧ φ.holds σ f π

/-- Helper specification padding `cofSpecPred` so `σ = State.empty` (`y = 0`) is always accepted,
giving a canonical nonempty finite-example solution `Stmt.noop` on `d = [State.empty]`. -/
private def cofPaddedSpecPred (g : Stmt) (p : State × (Stmt × State)) : Bool :=
  let σ := p.1
  let f := p.2.1
  let π := p.2.2
  let y := (σ.get 0).toNat
  let z := π.get 0
  let out := z.toNat
  let q := out.unpair.1
  let t := out.unpair.2
  decide (σ = State.empty) ||
    (decide (0 ≤ z ∧ q = encode f) &&
      (decide (y ≤ q) || (execStmt t g (State.initNat y)).isSome))

private theorem primrec_cofPaddedSpecPred : Primrec₂ cofPaddedSpecPred := by
  have hg : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.1) := Primrec.fst
  have hσ : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hπ : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hy := primrec_int_toNat.comp (primrec_state_get.comp hσ (Primrec.const 0))
  have hz := primrec_state_get.comp hπ (Primrec.const 0)
  have hout := primrec_int_toNat.comp hz
  have hq := Primrec.fst.comp (Primrec.unpair.comp hout)
  have ht := Primrec.snd.comp (Primrec.unpair.comp hout)
  have hempty := (Primrec.eq.comp hσ (Primrec.const State.empty)).decide
  have h1 := Primrec.and.comp (primrec_int_le.comp (Primrec.const (0 : ℤ)) hz)
    (Primrec.eq.comp hq (Primrec.encode.comp hf)).decide
  have h2 := (Primrec.nat_le.comp hy hq).decide
  have h3 := Primrec.option_isSome.comp
    (primrec_execStmt.comp (ht.pair (hg.pair (primrec_state_initNat.comp hy))))
  refine (Primrec.or.comp hempty (Primrec.and.comp h1 (Primrec.or.comp h2 h3))).of_eq
    fun ⟨g, σ, f, π⟩ ↦ ?_
  by_cases h0 : 0 ≤ π.get 0 <;> by_cases heq : (π.get 0).toNat.unpair.1 = encode f <;>
    simp [cofPaddedSpecPred, h0, heq]

private theorem exists_cof_padded_family :
    ∃ F : Stmt → PrimSpec, Computable F ∧
      (∀ g, IsSolution gImp {σ | σ ∈ [State.empty]} (F g) Stmt.noop) ∧
      (∀ g, COF_IMP g ↔ Realizable gImp Set.univ (F g)) := by
  obtain ⟨F, hF_prim, hF_spec⟩ := PrimCode.exists_primrec_family primrec_cofPaddedSpecPred
  refine ⟨fun g ↦ ⟨F g⟩, (primrec_primSpec_mk.comp hF_prim).to_comp, fun g ↦ ?_, fun g ↦ ?_⟩
  · refine ⟨mem_gImp Stmt.noop, fun σ hσ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, List.mem_singleton] at hσ
    subst hσ
    refine ⟨State.empty, evalStmt_noop _, ?_⟩
    have h := (hF_spec g (State.empty, Stmt.noop, State.empty)).2 (by simp [cofPaddedSpecPred])
    simpa [PrimSpec.holds_iff, encode_prod_val] using h
  · have hholds : ∀ σ f π, (⟨F g⟩ : PrimSpec).holds σ f π ↔
        cofPaddedSpecPred g (σ, f, π) = true := by
      intro σ f π
      simpa [PrimSpec.holds_iff, encode_prod_val] using hF_spec g (σ, f, π)
    constructor
    · intro hg
      rw [cof_imp_iff_bddAbove] at hg
      obtain ⟨m, hm⟩ := hg
      let haltsCheck : ℕ → ℕ → Bool := fun p t ↦
        decide (p.unpair.2 ≤ p.unpair.1) || (execStmt t g (State.initNat p.unpair.2)).isSome
      have hhaltsCheck : Primrec₂ haltsCheck := by
        have hq : Primrec (fun u : ℕ × ℕ ↦ u.1.unpair.1) :=
          Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
        have hy : Primrec (fun u : ℕ × ℕ ↦ u.1.unpair.2) :=
          Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
        have hle := (Primrec.nat_le.comp hy hq).decide
        have hex := Primrec.option_isSome.comp
          (primrec_execStmt.comp
            (Primrec.snd.pair ((Primrec.const g).pair (primrec_state_initNat.comp hy))))
        exact Primrec.or.comp hle hex
      have hrfind : Partrec (fun p : ℕ ↦ Nat.rfind fun t ↦ Part.some (haltsCheck p t)) :=
        Partrec.rfind (hhaltsCheck.to_comp.of_eq fun _ ↦ rfl)
      have hpairOut : Partrec (fun p : ℕ ↦
          (Nat.rfind fun t ↦ Part.some (haltsCheck p t)).map (fun t ↦ Nat.pair p.unpair.1 t)) :=
        Partrec.map hrfind
          (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
            Primrec.snd).to_comp
      obtain ⟨cFuel, hcFuel⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hpairOut)
      let clamp : Stmt := .ifThen (.lt (.var 0) .zero) (.assign 0 .zero)
      let wrap : Nat.Partrec.Code → Stmt := fun c ↦ padStmt m (.seq clamp (compile c))
      have hwrap : Primrec wrap :=
        primrec_padStmt.comp (Primrec.const m)
          (primrec_stmt_seq.comp (Primrec.const clamp) primrec_compile)
      let R : Nat.Partrec.Code → Nat.Partrec.Code := fun c ↦ cFuel.curry (encode (wrap c))
      have hR : Computable R :=
        Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cFuel)
          (Primrec.encode.comp hwrap).to_comp
      obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point hR
      let f : Stmt := wrap c
      have hm_le : m ≤ encode f := le_encode_padStmt m _
      refine ⟨f, mem_gImp f, fun σ _ ↦ ?_⟩
      set y : ℕ := (σ.get 0).toNat
      have hex_t : ∃ t, haltsCheck (Nat.pair (encode f) y) t = true := by
        by_cases hy : y ≤ encode f
        · exact ⟨0, by simp [haltsCheck, hy]⟩
        · have hhalt : ImpHalts g y := by
            by_contra hnh; have := hm y hnh; omega
          obtain ⟨πg, hπg⟩ := hhalt
          obtain ⟨t, ht⟩ := evalStmt_iff_exists_execStmt.1 hπg
          exact ⟨t, by simp [haltsCheck, ht]⟩
      have hdom_rf : (Nat.rfind fun t ↦ Part.some (haltsCheck (Nat.pair (encode f) y) t)).Dom :=
        Nat.rfind_dom.2 ⟨hex_t.choose, by simp [hex_t.choose_spec], fun _ ↦ trivial⟩
      set t := (Nat.rfind fun t ↦ Part.some (haltsCheck (Nat.pair (encode f) y) t)).get hdom_rf
      have ht_mem : t ∈ Nat.rfind fun t ↦ Part.some (haltsCheck (Nat.pair (encode f) y) t) :=
        Part.get_mem hdom_rf
      have ht_ok : haltsCheck (Nat.pair (encode f) y) t = true := by
        simpa using (Nat.mem_rfind.1 ht_mem).1
      have hout_mem : Nat.pair (encode f) t ∈ c.eval y := by
        rw [← hc]
        simp only [R, Nat.Partrec.Code.eval_curry, hcFuel, Part.mem_map_iff]
        exact ⟨t, ht_mem, by simp [f]⟩
      have hclamp : ∃ τ : State, EvalStmt clamp σ τ ∧ τ.get 0 = (y : ℤ) := by
        by_cases hneg : σ.get 0 < 0
        · have hb : evalBExp σ (.lt (.var 0) .zero) = true := by simp [hneg]
          refine ⟨σ.set 0 0, EvalStmt.ifTrue hb (EvalStmt.assign 0 .zero σ), ?_⟩
          have : y = 0 := Int.toNat_of_nonpos (le_of_lt hneg)
          simp [this]
        · have hb : evalBExp σ (.lt (.var 0) .zero) = false := by simp [hneg]
          exact ⟨σ, EvalStmt.ifFalse hb, (Int.toNat_of_nonneg (not_lt.1 hneg)).symm⟩
      obtain ⟨τ, hτ_clamp, hτ0⟩ := hclamp
      obtain ⟨π, hπ_eval, hπ0⟩ := (compile_correct c τ y hτ0).1 (Nat.pair (encode f) t) hout_mem
      refine ⟨π, (evalStmt_padStmt_iff m _ σ π).2 (EvalStmt.seq hτ_clamp hπ_eval), ?_⟩
      rw [hholds]
      simp only [cofPaddedSpecPred, hπ0, Int.natCast_nonneg, Int.toNat_natCast, Nat.unpair_pair,
        and_self, decide_true, Bool.true_and, Bool.or_eq_true]
      right
      simpa [haltsCheck, y] using ht_ok
    · rintro ⟨f, -, hf⟩
      rw [cof_imp_iff_bddAbove]
      refine ⟨max 1 (encode f), fun y hnh ↦ ?_⟩
      by_cases hy0 : y = 0
      · omega
      · obtain ⟨π, -, hφ⟩ := hf (State.initNat y) trivial
        rw [hholds] at hφ
        have hne_empty : State.initNat y ≠ State.empty := by
          intro heq
          have hget := congrArg (fun s : State ↦ s.get 0) heq
          simp only [State.get_initNat, State.get_empty] at hget
          omega
        simp only [cofPaddedSpecPred, hne_empty, decide_false, Bool.false_or, State.get_initNat,
          Int.toNat_natCast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hφ
        rcases hφ with ⟨⟨-, hq⟩, hle | hex⟩
        · omega
        · exact absurd (by
            obtain ⟨πg, hπg⟩ := Option.isSome_iff_exists.1 hex
            exact ⟨πg, evalStmt_iff_exists_execStmt.2 ⟨_, hπg⟩⟩) hnh

/-- **Corollary `cor:generalizability` (Core uncomputability, `6variants.tex:127-134`)**:
There cannot exist a partial computable generalization algorithm `gen` that, given any synthesis
problem `(G, φ)`, nonempty finite example list `d`, and solution `f_d` on `d`, outputs a solution
to `(G, Set.univ, φ)` whenever `(G, Set.univ, φ)` is realizable. -/
theorem no_computable_generalizer :
    ¬∃ gen : (((RTG × PrimSpec) × List State) × Stmt) →. Stmt,
      Partrec gen ∧
      ∀ (G : RTG) (φ : PrimSpec) (d : List State) (f_d : Stmt),
        d ≠ [] → IsSolution G {σ | σ ∈ d} φ f_d → Realizable G Set.univ φ →
        ∃ f ∈ gen (((G, φ), d), f_d), IsSolution G Set.univ φ f := by
  rintro ⟨gen, hgen_part, hgen_spec⟩
  obtain ⟨F, hF_comp, hF_noop, hF_iff⟩ := exists_cof_padded_family
  -- Compose `gen` with `g ↦ (((gImp, F g), [State.empty]), Stmt.noop)` for `COF_IMP ∈ Π_2^0`.
  let arg : Stmt → ((RTG × PrimSpec) × List State) × Stmt :=
    fun g ↦ (((gImp, F g), [State.empty]), Stmt.noop)
  have harg : Computable arg :=
    ((((Computable.const gImp).pair hF_comp).pair (Computable.const [State.empty])).pair
      (Computable.const Stmt.noop))
  have hcomp : Partrec (fun g : Stmt ↦ gen (arg g)) := hgen_part.comp harg
  -- Translate `gen (arg g)` to an explicit `Nat.Partrec.Code` via `evaln`.
  have hnat : Nat.Partrec (fun n : ℕ ↦ (gen (arg (ofNat Stmt n))).map encode) :=
    Partrec.nat_iff.1
      ((Partrec.map hcomp (Primrec.encode.comp Primrec.snd).to₂.to_comp).comp
        (Computable.ofNat (α := Stmt)))
  obtain ⟨cGen, hcGen⟩ := Nat.Partrec.Code.exists_code.1 hnat
  have hcGen_eq : ∀ g : Stmt, cGen.eval (encode g) = (gen (arg g)).map encode := fun g ↦ by
    simpa [ofNat_encode] using congrFun hcGen (encode g)
  -- Show `COF_IMP` is in `Π_2^0` via halting of `cGen` and universal verification of its output.
  have hdom_sig1 : InSigma 1 (fun g : Stmt ↦ (gen (arg g)).Dom) := by
    refine isSigma_one_iff.2
      ⟨fun p : Stmt × ℕ ↦ (cGen.evaln p.2 (encode p.1)).isSome, ?_, fun g ↦ ?_⟩
    · have hprim : Primrec (fun p : Stmt × ℕ ↦ (cGen.evaln p.2 (encode p.1)).isSome) :=
        Primrec.option_isSome.comp <|
          Nat.Partrec.Code.primrec_evaln.comp
            ((Primrec.snd.pair (Primrec.const cGen)).pair (Primrec.encode.comp Primrec.fst))
      exact hprim.computableIn
    · have hdom_map : (gen (arg g)).Dom ↔ ((gen (arg g)).map encode).Dom := by
        simp [Part.dom_iff_mem]
      rw [hdom_map, ← hcGen_eq g, Part.dom_iff_mem]
      simp only [Option.isSome_iff_exists, Nat.Partrec.Code.evaln_complete]
      exact ⟨fun ⟨y, k, hk⟩ ↦ ⟨k, y, hk⟩, fun ⟨k, y, hk⟩ ↦ ⟨y, k, hk⟩⟩
  have hsol_pi2 : InPi 2 (fun g : Stmt ↦
      ∀ p : ℕ, ∃ w : ℕ,
        match cGen.evaln p.unpair.1 (encode g) with
        | none => True
        | some fCode =>
          let f := ofNat Stmt fCode
          let σ := decodeState p.unpair.2
          let π := decodeState w.unpair.1
          checkSemBeta f σ π w.unpair.2.unpair.1 w.unpair.2.unpair.2 = true ∧
            (F g).holds σ f π) := by
    let chk : (Stmt × ℕ) × ℕ → Bool := fun q ↦
      let g := q.1.1
      let k := q.1.2.unpair.1
      let σ : State := decodeState q.1.2.unpair.2
      let π : State := decodeState q.2.unpair.1
      let av := q.2.unpair.2.unpair.1
      let bv := q.2.unpair.2.unpair.2
      match cGen.evaln k (encode g) with
      | none => true
      | some fCode =>
        let f := ofNat Stmt fCode
        checkSemBeta f σ π av bv && (F g).evalBool σ f π
    have hchk : Computable chk := by
      have hg : Computable (fun q : (Stmt × ℕ) × ℕ ↦ q.1.1) :=
        Computable.fst.comp Computable.fst
      have hk : Computable (fun q : (Stmt × ℕ) × ℕ ↦ q.1.2.unpair.1) :=
        Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))
      have hσ : Computable (fun q : (Stmt × ℕ) × ℕ ↦ decodeState q.1.2.unpair.2) :=
        primrec_decodeState.to_comp.comp
          (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
      have hπ : Computable (fun q : (Stmt × ℕ) × ℕ ↦ decodeState q.2.unpair.1) :=
        primrec_decodeState.to_comp.comp
          (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      have hu2 : Computable (fun q : (Stmt × ℕ) × ℕ ↦ q.2.unpair.2) :=
        Computable.snd.comp (Computable.unpair.comp Computable.snd)
      have hav := Computable.fst.comp (Computable.unpair.comp hu2)
      have hbv := Computable.snd.comp (Computable.unpair.comp hu2)
      have hevaln : Computable (fun q : (Stmt × ℕ) × ℕ ↦
          cGen.evaln q.1.2.unpair.1 (encode q.1.1)) :=
        Nat.Partrec.Code.primrec_evaln.to_comp.comp
          ((hk.pair (Computable.const cGen)).pair (Primrec.encode.to_comp.comp hg))
      have hbody : Computable₂ (fun (q : (Stmt × ℕ) × ℕ) (fCode : ℕ) ↦
          let f := ofNat Stmt fCode
          let σ := decodeState q.1.2.unpair.2
          let π := decodeState q.2.unpair.1
          checkSemBeta f σ π q.2.unpair.2.unpair.1 q.2.unpair.2.unpair.2 &&
            (F q.1.1).evalBool σ f π) := by
        have hf : Computable (fun u : ((Stmt × ℕ) × ℕ) × ℕ ↦ ofNat Stmt u.2) :=
          (Computable.ofNat (α := Stmt)).comp Computable.snd
        have hsem := primrec_checkSemBeta.to_comp.comp
          (((hf.pair (hσ.comp Computable.fst)).pair (hπ.comp Computable.fst)).pair
            ((hav.comp Computable.fst).pair (hbv.comp Computable.fst)))
        have hspec := computable_primSpec_evalBool.comp
          (((hF_comp.comp (hg.comp Computable.fst)).pair (hσ.comp Computable.fst)).pair
            (hf.pair (hπ.comp Computable.fst)))
        exact Primrec.and.to_comp.comp hsem hspec
      exact (Computable.option_casesOn hevaln (Computable.const true) hbody).of_eq fun q ↦ by
        simp only [chk]; cases cGen.evaln q.1.2.unpair.1 (encode q.1.1) <;> rfl
    have hsig1 : InSigma 1 (fun p : Stmt × ℕ ↦ ∃ w : ℕ, chk (p, w) = true) :=
      isSigma_one_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun _ ↦ Iff.rfl⟩
    refine isPi_succ_iff.2 ⟨_, hsig1, fun g ↦ ?_⟩
    refine forall_congr' fun p ↦ exists_congr fun w ↦ ?_
    simp only [chk]
    cases cGen.evaln p.unpair.1 (encode g) <;> simp [PrimSpec.evalBool_eq_true_iff]
  have hcof_pi2 : InPi 2 COF_IMP := by
    refine (hdom_sig1.pi_succ.and hsol_pi2).of_eq fun g ↦ ?_
    rw [hF_iff g]
    constructor
    · rintro ⟨hdom, hall⟩
      set f := (gen (arg g)).get hdom
      have hf_mem : f ∈ gen (arg g) := Part.get_mem hdom
      have hcode_mem : encode f ∈ cGen.eval (encode g) := by
        rw [hcGen_eq g, Part.mem_map_iff]
        exact ⟨f, hf_mem, rfl⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hcode_mem
      rw [Option.mem_def] at hk
      refine ⟨f, mem_gImp f, fun σ _ ↦ ?_⟩
      obtain ⟨w, hw⟩ := hall (Nat.pair k (encode σ))
      simp only [Nat.unpair_pair, hk, ofNat_encode, decodeState_encode] at hw
      exact ⟨decodeState w.unpair.1, (evalStmt_iff_exists_checkSemBeta _ _ _).2 ⟨_, _, hw.1⟩, hw.2⟩
    · intro hreal
      obtain ⟨f, hf_mem, hf_sol⟩ :=
        hgen_spec gImp (F g) [State.empty] Stmt.noop (by decide) (hF_noop g) hreal
      refine ⟨Part.dom_iff_mem.2 ⟨f, hf_mem⟩, fun p ↦ ?_⟩
      cases hval : cGen.evaln p.unpair.1 (encode g) with
      | none => exact ⟨0, trivial⟩
      | some fCode =>
        have hmem_c : fCode ∈ cGen.eval (encode g) :=
          Nat.Partrec.Code.evaln_complete.2 ⟨p.unpair.1, hval⟩
        rw [hcGen_eq g, Part.mem_map_iff] at hmem_c
        obtain ⟨f', hf'_mem, hf'_enc⟩ := hmem_c
        have hfeq : f' = f := Part.mem_unique hf'_mem hf_mem
        have hof : ofNat Stmt fCode = f := by rw [← hf'_enc, hfeq, ofNat_encode]
        obtain ⟨π, hπ_eval, hφ⟩ := hf_sol.2 (decodeState p.unpair.2) trivial
        obtain ⟨av, bv, hsem⟩ := (evalStmt_iff_exists_checkSemBeta _ _ _).1 hπ_eval
        refine ⟨Nat.pair (encode π) (Nat.pair av bv), ?_⟩
        simpa [Nat.unpair_pair, decodeState_encode, hof] using ⟨hsem, hφ⟩
  exact not_isPi_of_manyOneHard_sigma sigmaComplete_three_cof_imp.2 hcof_pi2.succ

/-- **Corollary `cor:generalizability` (Oracle upper bound, `6variants.tex:159-163`)**:
Relative to a $\Sigma_2^0$-complete ($\mathbf{0}''$) counterexample oracle `Set.jump^[2] ∅`,
there exists a partial oracle-computable generalization search algorithm that terminates with a
valid solution for every realizable synthesis problem `(G, φ)`. -/
theorem exists_generalizer_recursiveIn_jump_two :
    ∃ gen : (RTG × PrimSpec) →. Stmt,
      RecursiveIn {(Set.jump^[2] (∅ : Set ℕ)).oracle} gen ∧
      ∀ (G : RTG) (φ : PrimSpec), Realizable G Set.univ φ →
        ∃ f ∈ gen (G, φ), IsSolution G Set.univ φ f := by
  have hsol_pi2 : InPi 2 (fun p : (RTG × PrimSpec) × Stmt ↦
      IsSolution p.1.1 Set.univ p.1.2 p.2) := by
    let chk : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ → Bool := fun p ↦
      let G := p.1.1.1.1
      let φ := p.1.1.1.2
      let f := p.1.1.2
      let σ : State := decodeState p.1.2
      let π : State := decodeState p.2.unpair.1
      let av := p.2.unpair.2.unpair.1
      let bv := p.2.unpair.2.unpair.2
      G.memBool f && checkSemBeta f σ π av bv && φ.evalBool σ f π
    have hchk : Computable chk := by
      have hG : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦ p.1.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hφ : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦ p.1.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hf : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦ p.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hσ : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦ decodeState p.1.2) :=
        primrec_decodeState.comp (Primrec.snd.comp Primrec.fst)
      have hπ : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦
          decodeState p.2.unpair.1) :=
        primrec_decodeState.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      have hav : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦
          p.2.unpair.2.unpair.1) :=
        Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      have hbv : Primrec (fun p : (((RTG × PrimSpec) × Stmt) × ℕ) × ℕ ↦
          p.2.unpair.2.unpair.2) :=
        Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      have hmem := primrec_rtg_memBool.comp hG hf
      have hsem := primrec_checkSemBeta.comp (((hf.pair hσ).pair hπ).pair (hav.pair hbv))
      have hspec := computable_primSpec_evalBool.comp (((hφ.pair hσ).pair (hf.pair hπ)).to_comp)
      exact Primrec.and.to_comp.comp (Primrec.and.comp hmem hsem).to_comp hspec
    have hsig1 : InSigma 1 (fun q : ((RTG × PrimSpec) × Stmt) × ℕ ↦
        ∃ w : ℕ, chk (q, w) = true) :=
      isSigma_one_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun _ ↦ Iff.rfl⟩
    refine isPi_succ_iff.2 ⟨_, hsig1, fun ⟨⟨G, φ⟩, f⟩ ↦ ?_⟩
    simp only [IsSolution, Set.mem_univ, forall_true_left, evalStmt_iff_exists_checkSemBeta]
    constructor
    · rintro ⟨hG, hf⟩ σCode
      obtain ⟨π, ⟨av, bv, hsem⟩, hφ⟩ := hf (decodeState σCode)
      refine ⟨Nat.pair (encode π) (Nat.pair av bv), ?_⟩
      have hmem : G.memBool f = true := hG
      simp [chk, hmem, hsem, decodeState_encode, PrimSpec.evalBool_eq_true_iff, hφ]
    · intro h
      have h0 := h 0
      obtain ⟨w0, hw0⟩ := h0
      simp only [chk, Bool.and_eq_true] at hw0
      refine ⟨hw0.1.1, fun σ ↦ ?_⟩
      obtain ⟨w, hw⟩ := h (encode σ)
      simp only [chk, decodeState_encode, Bool.and_eq_true, PrimSpec.evalBool_eq_true_iff] at hw
      exact ⟨decodeState w.unpair.1, ⟨w.unpair.2.unpair.1, w.unpair.2.unpair.2, hw.1.2⟩, hw.2⟩
  have hsol_sig0 : IsSigma (Set.jump^[2] (∅ : Set ℕ)) 0
      (fun p : (RTG × PrimSpec) × Stmt ↦ IsSolution p.1.1 Set.univ p.1.2 p.2) :=
    isDelta_add_one_iff_isSigma_zero_iterate_jump.1 hsol_pi2.delta_succ
  obtain ⟨decSol, hdecSol_comp, hdecSol_iff⟩ := isSigma_zero_iff.1 hsol_sig0
  have hnotDec : ComputableIn {(Set.jump^[2] (∅ : Set ℕ)).oracle}
      (fun x : (RTG × PrimSpec) × Stmt ↦ !decSol x) :=
    Primrec.not.computableIn.comp hdecSol_comp
  let decN : ℕ →. ℕ := fun n ↦
    Part.bind (decode (α := (RTG × PrimSpec) × Stmt) n) fun x ↦ Part.some (encode (!decSol x))
  have hdecN : Nat.RecursiveIn {(Set.jump^[2] (∅ : Set ℕ)).oracle} decN := hnotDec
  have hsearch : Nat.RecursiveIn {(Set.jump^[2] (∅ : Set ℕ)).oracle}
      (fun a ↦ Nat.rfind fun k ↦ (fun m ↦ decide (m = 0)) <$> decN (Nat.pair a k)) :=
    Nat.RecursiveIn.rfind hdecN
  let gen : (RTG × PrimSpec) →. Stmt := fun p ↦
    (Nat.rfind fun k ↦ Part.some (decSol (p, ofNat Stmt k))).map (ofNat Stmt)
  refine ⟨gen, ?_, fun G φ hreal ↦ ?_⟩
  · refine hsearch.of_eq fun a ↦ ?_
    change Nat.rfind _ = Part.bind (decode (α := RTG × PrimSpec) a) fun p ↦ (gen p).map encode
    cases hdec : decode (α := RTG × PrimSpec) a with
    | none =>
      rw [Part.coe_none, Part.bind_none, Part.eq_none_iff']
      intro hdom
      obtain ⟨k, hk, -⟩ := Nat.rfind_dom.1 hdom
      have hdecNone : decode (α := (RTG × PrimSpec) × Stmt) (Nat.pair a k) = none := by
        rw [decode_prod_val]
        simp [hdec]
      have hnone : decN (Nat.pair a k) = Part.none := by
        dsimp only [decN]
        rw [hdecNone, Part.coe_none, Part.bind_none]
      simp [hnone] at hk
    | some p =>
      have hdecPair : ∀ k, decode (α := (RTG × PrimSpec) × Stmt) (Nat.pair a k) =
          some (p, ofNat Stmt k) := fun k ↦ by
        rw [decode_prod_val]
        simp [hdec, decode_eq_ofNat]
      have hmap : ∀ k, (fun m ↦ decide (m = 0)) <$> decN (Nat.pair a k) =
          Part.some (decSol (p, ofNat Stmt k)) := fun k ↦ by
        have hstep : decN (Nat.pair a k) = Part.some (encode (!decSol (p, ofNat Stmt k))) := by
          dsimp only [decN]
          rw [hdecPair k, Part.coe_some, Part.bind_some]
        rw [hstep]
        cases decSol (p, ofNat Stmt k) <;> rfl
      simp only [hmap, Part.coe_some, Part.bind_some, gen, Part.map_map, Function.comp_def,
        encode_ofNat]
      symm
      exact Part.map_id' (fun _ ↦ rfl) _
  · obtain ⟨f, hG, hf⟩ := hreal
    have hsol : IsSolution G Set.univ φ f := ⟨hG, hf⟩
    have hdec_f : decSol ((G, φ), f) = true := (hdecSol_iff ((G, φ), f)).2 hsol
    have hdom : (Nat.rfind fun k ↦ Part.some (decSol ((G, φ), ofNat Stmt k))).Dom :=
      Nat.rfind_dom.2 ⟨encode f, by simpa [ofNat_encode] using hdec_f, fun _ ↦ trivial⟩
    set k := (Nat.rfind fun k ↦ Part.some (decSol ((G, φ), ofNat Stmt k))).get hdom
    have hk_mem : k ∈ Nat.rfind fun k ↦ Part.some (decSol ((G, φ), ofNat Stmt k)) :=
      Part.get_mem hdom
    have hdec_true : decSol ((G, φ), ofNat Stmt k) = true := by
      simpa using (Nat.mem_rfind.1 hk_mem).1
    refine ⟨ofNat Stmt k, ?_, (hdecSol_iff _).1 hdec_true⟩
    simp only [gen, Part.mem_map_iff]
    exact ⟨k, hk_mem, rfl⟩

/-- **Formalization Note Disproof (`cor:generalizability`, `6variants.tex:133`)**:
The general decision problem `GEN` — given `(G, φ, d, f_d)`, does `f_d` solve `(G, d, φ)` and
admit a generalization solving `(G, Set.univ, φ)`? — is $\Sigma_3^0$-complete (and NOT in
$\Sigma_2^0$). -/
@[expose]
def GEN : Problem (((RTG × PrimSpec) × List State) × Stmt) :=
  fun p ↦ IsSolution p.1.1.1 {σ | σ ∈ p.1.2} p.1.1.2 p.2 ∧
    Realizable p.1.1.1 Set.univ p.1.1.2

/-- **`GEN` is $\Sigma_3^0$-complete** (formalizing the decision-problem complexity of
`cor:generalizability`). -/
theorem sigmaComplete_three_gen : SigmaComplete 3 GEN := by
  constructor
  · -- `IsSolution G d φ f_d` is `Σ_1^0` (finite conjunction of `Σ_1^0`), and `SYNTH` is `Σ_3^0`.
    have hfin_sig1 : InSigma 1 (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦
        IsSolution p.1.1.1 {σ | σ ∈ p.1.2} p.1.1.2 p.2) := by
      let chk : (((RTG × PrimSpec) × List State) × Stmt) × ℕ → Bool := fun q ↦
        let G := q.1.1.1.1
        let φ := q.1.1.1.2
        let d := q.1.1.2
        let f := q.1.2
        let ws : List (State × (ℕ × ℕ)) := decodeList q.2
        G.memBool f && decide (ws.length = d.length) &&
          (List.range d.length).all fun i ↦
            let σ := (d[i]?).getD State.empty
            let w := (ws[i]?).getD (State.empty, (0, 0))
            checkSemBeta f σ w.1 w.2.1 w.2.2 && φ.evalBool σ f w.1
      have hchk : Computable chk := by
        have hG : Computable (fun q : (((RTG × PrimSpec) × List State) × Stmt) × ℕ ↦
            q.1.1.1.1) :=
          Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        have hφ : Computable (fun q : (((RTG × PrimSpec) × List State) × Stmt) × ℕ ↦
            q.1.1.1.2) :=
          Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        have hd : Computable (fun q : (((RTG × PrimSpec) × List State) × Stmt) × ℕ ↦
            q.1.1.2) :=
          Computable.snd.comp (Computable.fst.comp Computable.fst)
        have hf : Computable (fun q : (((RTG × PrimSpec) × List State) × Stmt) × ℕ ↦ q.1.2) :=
          Computable.snd.comp Computable.fst
        have hws : Computable (fun q : (((RTG × PrimSpec) × List State) × Stmt) × ℕ ↦
            decodeList (α := State × (ℕ × ℕ)) q.2) :=
          primrec_decodeList.to_comp.comp Computable.snd
        have hmem := primrec_rtg_memBool.to_comp.comp hG hf
        have heqNat : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) :=
          (Primrec.eq.comp Primrec.fst Primrec.snd).decide
        have hlenEq := heqNat.to_comp.comp
          ((Primrec.list_length.to_comp.comp hws).pair (Primrec.list_length.to_comp.comp hd))
        have hrange := Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hd)
        have hitem : Computable₂
            (fun (q : (((RTG × PrimSpec) × List State) × Stmt) × ℕ) (i : ℕ) ↦
              let σ := (q.1.1.2[i]?).getD State.empty
              let w := ((decodeList (α := State × (ℕ × ℕ)) q.2)[i]?).getD (State.empty, (0, 0))
              checkSemBeta q.1.2 σ w.1 w.2.1 w.2.2 && q.1.1.1.2.evalBool σ q.1.2 w.1) := by
          have hσ := Primrec.option_getD.to_comp.comp
            (Primrec.list_getElem?.to_comp.comp (hd.comp Computable.fst) Computable.snd)
            (Computable.const State.empty)
          have hw := Primrec.option_getD.to_comp.comp
            (Primrec.list_getElem?.to_comp.comp (hws.comp Computable.fst) Computable.snd)
            (Computable.const (State.empty, (0, 0)))
          have hf' : Computable (fun u : ((((RTG × PrimSpec) × List State) × Stmt) × ℕ) × ℕ ↦
              u.1.1.2) := hf.comp Computable.fst
          have hφ' : Computable (fun u : ((((RTG × PrimSpec) × List State) × Stmt) × ℕ) × ℕ ↦
              u.1.1.1.1.2) := hφ.comp Computable.fst
          have hsem := primrec_checkSemBeta.to_comp.comp
            (((hf'.pair hσ).pair (Computable.fst.comp hw)).pair (Computable.snd.comp hw))
          have hspec := computable_primSpec_evalBool.comp
            ((hφ'.pair hσ).pair (hf'.pair (Computable.fst.comp hw)))
          exact Primrec.and.to_comp.comp hsem hspec
        exact Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp hmem hlenEq) (computable_list_all hrange hitem)
      refine isSigma_one_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun ⟨⟨⟨G, φ⟩, d⟩, f⟩ ↦ ?_⟩
      simp only [IsSolution, evalStmt_iff_exists_checkSemBeta]
      constructor
      · rintro ⟨hG, hf⟩
        have hex : ∀ σ : State, σ ∈ d →
            ∃ w : State × (ℕ × ℕ), checkSemBeta f σ w.1 w.2.1 w.2.2 = true ∧ φ.holds σ f w.1 := by
          intro σ hσ
          obtain ⟨π, ⟨av, bv, hsem⟩, hφ⟩ := hf σ hσ
          exact ⟨(π, av, bv), hsem, hφ⟩
        let ws := d.attach.map fun ⟨σ, hσ⟩ ↦ Classical.choose (hex σ hσ)
        refine ⟨encode ws, ?_⟩
        simp only [chk, decodeList_encode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range]
        refine ⟨⟨hG, by simp [ws]⟩, fun i hi ↦ ?_⟩
        have hspec := Classical.choose_spec (hex (d[i]'hi) (List.getElem_mem hi))
        have hws_len : i < ws.length := by simp [ws, hi]
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hws_len, Option.getD_some,
          ws, List.getElem_map, List.getElem_attach, hspec.1, PrimSpec.evalBool_eq_true_iff,
          hspec.2, and_self]
      · rintro ⟨code, hcode⟩
        simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          at hcode
        refine ⟨hcode.1.1, fun σ hσ ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hσ
        have h := hcode.2 i hi
        simp only [List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem
            (by omega : i < (decodeList (α := State × (ℕ × ℕ)) code).length),
          Option.getD_some, PrimSpec.evalBool_eq_true_iff] at h
        let w := (decodeList (α := State × (ℕ × ℕ)) code)[i]'(by omega)
        exact ⟨w.1, ⟨w.2.1, w.2.2, h.1⟩, h.2⟩
    have hsynth3 : InSigma 3 (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦
        Realizable p.1.1.1 Set.univ p.1.1.2) :=
      inSigma_three_synth.preimage
        ((Computable.fst.comp Computable.fst) |> computableIn_empty_iff.2)
    exact (hfin_sig1.of_le (by decide : 1 ≤ 3)).and hsynth3
  · intro Q hQ
    obtain ⟨F, hF_comp, hF_noop, hF_iff⟩ := exists_cof_padded_family
    have hred : ManyOneReducible COF_IMP GEN := by
      refine ⟨fun g ↦ (((gImp, F g), [State.empty]), Stmt.noop),
        ((((Computable.const gImp).pair hF_comp).pair (Computable.const [State.empty])).pair
          (Computable.const Stmt.noop)), fun g ↦ ?_⟩
      simp only [GEN, hF_noop g, true_and]
      exact hF_iff g
    exact (sigmaComplete_three_cof_imp.2 Q hQ).trans hred

/-- **Formalization Note Disproof (`6variants.tex:133`)**: The general decision problem `GEN` is
NOT in $\Sigma_2^0$ (refuting the parenthetical "($\Sigma_2^0$-complete)" if read as a decision
problem on general `IMP` grammars). -/
theorem not_inSigma_two_gen : ¬InSigma 2 GEN :=
  fun h ↦ not_isPi_of_manyOneHard_sigma sigmaComplete_three_gen.2 h.pi_succ

/-! ### Example `ex:suboptimal`: CEGIS diverges even with a counterexample oracle -/

/-- Specification of Example `ex:suboptimal` (`6variants.tex:181-183`): on any state with
`x₀ = 0` and `x₁ ≥ 0`, requires output `x₀ = x₁` and `x₁ = x₁`. -/
private def suboptimalSpecPred (p : State × (Stmt × State)) : Bool :=
  let σ := p.1
  let π := p.2.2
  if decide (σ.get 0 = 0 ∧ 0 ≤ σ.get 1) then
    decide (π.get 0 = σ.get 1 ∧ π.get 1 = σ.get 1)
  else true

private theorem primrec_suboptimalSpecPred : Primrec suboptimalSpecPred := by
  have hσ : Primrec (fun p : State × (Stmt × State) ↦ p.1) := Primrec.fst
  have hπ : Primrec (fun p : State × (Stmt × State) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hσ0 := primrec_state_get.comp hσ (Primrec.const 0)
  have hσ1 := primrec_state_get.comp hσ (Primrec.const 1)
  have hπ0 := primrec_state_get.comp hπ (Primrec.const 0)
  have hπ1 := primrec_state_get.comp hπ (Primrec.const 1)
  have hcond := Primrec.and.comp (Primrec.eq.comp hσ0 (Primrec.const (0 : ℤ))).decide
    (primrec_int_le.comp (Primrec.const (0 : ℤ)) hσ1)
  have hreq := ((Primrec.eq.comp hπ0 hσ1).and (Primrec.eq.comp hπ1 hσ1)).decide
  refine (Primrec.cond hcond hreq (Primrec.const true)).of_eq fun ⟨σ, f, π⟩ ↦ ?_
  by_cases h0 : σ.get 0 = 0 <;> by_cases h1 : 0 ≤ σ.get 1 <;>
    simp [suboptimalSpecPred, h0, h1]

/-- Concrete `PrimSpec` realizing Example `ex:suboptimal` (`6variants.tex:181-183`). -/
noncomputable def suboptimalSpec : PrimSpec :=
  ⟨(PrimCode.exists_code_bool primrec_suboptimalSpecPred).choose⟩

/-- Characterization of `suboptimalSpec.holds`. -/
theorem suboptimalSpec_holds_iff (σ : State) (f : Stmt) (π : State) :
    suboptimalSpec.holds σ f π ↔
      (σ.get 0 = 0 ∧ 0 ≤ σ.get 1 → π.get 0 = σ.get 1 ∧ π.get 1 = σ.get 1) := by
  have h := (PrimCode.exists_code_bool primrec_suboptimalSpecPred).choose_spec (σ, f, π)
  have h' : suboptimalSpec.holds σ f π ↔ suboptimalSpecPred (σ, f, π) = true := by
    simpa [suboptimalSpec, PrimSpec.holds_iff, encode_prod_val] using h
  rw [h']
  simp only [suboptimalSpecPred]
  by_cases hc : σ.get 0 = 0 ∧ 0 ≤ σ.get 1
  · simp [hc]
  · simp [hc]

/-- Helper statement chaining `if ofNat a == x₁ then x₀ := ofNat a` for all `a ∈ as`. -/
private def suboptimalChain : List ℕ → Stmt
  | [] => .assign 0 .zero
  | a :: as =>
    .seq (suboptimalChain as) (.ifThen (.eq (AExp.ofNat a) (.var 1)) (.assign 0 (AExp.ofNat a)))

private theorem mem_gSuboptimal_chain (as : List ℕ) : gSuboptimal.mem (suboptimalChain as) := by
  induction as with
  | nil => exact mem_gSuboptimal_assign0 (derivesAExp_gSuboptimal_ofNat 0)
  | cons a as ih =>
    exact mem_gSuboptimal_seq ih
      (mem_gSuboptimal_ifEqVar1 (derivesAExp_gSuboptimal_ofNat a)
        (mem_gSuboptimal_assign0 (derivesAExp_gSuboptimal_ofNat a)))

private theorem evalStmt_suboptimalChain (as : List ℕ) (σ : State) :
    ∃ π : State, EvalStmt (suboptimalChain as) σ π ∧
      π.get 1 = σ.get 1 ∧
      (∀ a ∈ as, σ.get 1 = (a : ℤ) → π.get 0 = (a : ℤ)) := by
  induction as with
  | nil =>
    refine ⟨σ.set 0 0, EvalStmt.assign 0 .zero σ, State.get_set_ne σ (by decide) 0,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons a as ih =>
    obtain ⟨τ, hτ, hτ1, hτ0⟩ := ih
    by_cases heq : σ.get 1 = (a : ℤ)
    · have hb : evalBExp τ (.eq (AExp.ofNat a) (.var 1)) = true := by
        simp [evalAExp_ofNat, hτ1, heq]
      have hass : EvalStmt (.assign 0 (AExp.ofNat a)) τ (τ.set 0 (a : ℤ)) := by
        simpa [evalAExp_ofNat] using EvalStmt.assign 0 (AExp.ofNat a) τ
      refine ⟨τ.set 0 (a : ℤ), EvalStmt.seq hτ (EvalStmt.ifTrue hb hass),
        by rw [State.get_set_ne τ (by decide), hτ1], fun b hb hσ1 ↦ ?_⟩
      have : (b : ℤ) = (a : ℤ) := by rw [← hσ1, heq]
      have hba : b = a := by omega
      subst hba; simp
    · have hb : evalBExp τ (.eq (AExp.ofNat a) (.var 1)) = false := by
        simp only [evalBExp_eq, evalAExp_var, evalAExp_ofNat, hτ1, decide_eq_false_iff_not]
        intro h; exact heq h.symm
      refine ⟨τ, EvalStmt.seq hτ (EvalStmt.ifFalse hb), hτ1, fun b hb_mem hσ1 ↦ ?_⟩
      rcases List.mem_cons.1 hb_mem with rfl | hmem
      · exact absurd hσ1 heq
      · exact hτ0 b hmem hσ1

/-- **Example `ex:suboptimal` (Part 1, `6variants.tex:185-186`)**: Over any finite set of input
states `d`, Example `ex:suboptimal` is realizable in `gSuboptimal`. -/
theorem ex_suboptimal_realizable_finite (d : List State) :
    Realizable gSuboptimal {σ | σ ∈ d} suboptimalSpec := by
  let as := d.map fun σ ↦ (σ.get 1).toNat
  refine ⟨suboptimalChain as, mem_gSuboptimal_chain as, fun σ hσ ↦ ?_⟩
  obtain ⟨π, hπ, hπ1, hπ0⟩ := evalStmt_suboptimalChain as σ
  refine ⟨π, hπ, (suboptimalSpec_holds_iff _ _ _).2 fun ⟨_, hnonneg⟩ ↦ ?_⟩
  have ha_mem : (σ.get 1).toNat ∈ as := List.mem_map.2 ⟨σ, hσ, rfl⟩
  have hcast : ((σ.get 1).toNat : ℤ) = σ.get 1 := Int.toNat_of_nonneg hnonneg
  exact ⟨by rw [hπ0 _ ha_mem hcast.symm, hcast], hπ1⟩

/-- Upper bound on all constant `AExp` values occurring in a statement from `gSuboptimal`. -/
private def aexpConstVal : AExp → ℕ
  | .zero => 0
  | .one => 1
  | .add e₁ e₂ => aexpConstVal e₁ + aexpConstVal e₂
  | _ => 0

private def maxSuboptimalConst : Stmt → ℕ
  | .assign _ e => aexpConstVal e
  | .seq s₁ s₂ => max (maxSuboptimalConst s₁) (maxSuboptimalConst s₂)
  | .ifThen _ s => maxSuboptimalConst s
  | .whileDo _ s => maxSuboptimalConst s

private theorem evalAExp_eq_aexpConstVal {e : AExp} (he : derivesAExp gSuboptimal 2 e = true)
    (σ : State) : evalAExp σ e = (aexpConstVal e : ℤ) := by
  induction e with
  | zero => rfl
  | one => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    rcases derivesAExp_gSuboptimal_cases he with h | h | ⟨a, b, h, ha, hb⟩
    · cases h
    · cases h
    · cases h
      simp [aexpConstVal, ih₁ ha, ih₂ hb]
  | var _ | sub _ _ | mul _ _ | div _ _ =>
    rcases derivesAExp_gSuboptimal_cases he with h | h | ⟨_, _, h, _, _⟩ <;> cases h

private theorem evalStmt_gSuboptimal_bound_le {s : Stmt} (hs : gSuboptimal.mem s)
    {σ π : State} (hev : EvalStmt s σ π) {B : ℕ} (hB : maxSuboptimalConst s ≤ B)
    (hbound : σ.get 0 ≤ (B : ℤ)) :
    π.get 0 ≤ (B : ℤ) ∧ π.get 1 = σ.get 1 := by
  induction s generalizing σ π with
  | assign v e =>
    rcases mem_gSuboptimal_cases hs with ⟨e', heq, he⟩ | ⟨_, _, heq, _, _⟩ | ⟨_, _, heq, _⟩
    · cases heq
      cases hev
      have hle : (aexpConstVal e : ℤ) ≤ (B : ℤ) := Int.ofNat_le.2 hB
      simp only [State.get_set_self, State.get_set_ne _ (by decide : (1 : ℕ) ≠ 0),
        evalAExp_eq_aexpConstVal he, hle, and_self]
    · cases heq
    · cases heq
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases mem_gSuboptimal_cases hs with ⟨_, heq, _⟩ | ⟨a, b, heq, ha, hb⟩ | ⟨_, _, heq, _⟩
    · cases heq
    · cases heq
      cases hev with
      | seq h1 h2 =>
        have hle1 : maxSuboptimalConst s₁ ≤ B := le_trans (le_max_left _ _) hB
        have hle2 : maxSuboptimalConst s₂ ≤ B := le_trans (le_max_right _ _) hB
        obtain ⟨hτ0, hτ1⟩ := ih₁ ha h1 hle1 hbound
        obtain ⟨hπ0, hπ1⟩ := ih₂ hb h2 hle2 hτ0
        exact ⟨hπ0, hπ1.trans hτ1⟩
    · cases heq
  | ifThen b s ih =>
    rcases mem_gSuboptimal_cases hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _, _⟩ | ⟨_, s', heq, hs'⟩
    · cases heq
    · cases heq
    · cases heq
      cases hev with
      | ifTrue _ hbody => exact ih hs' hbody hB hbound
      | ifFalse _ => exact ⟨hbound, rfl⟩
  | whileDo _ _ =>
    rcases mem_gSuboptimal_cases hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _, _⟩ | ⟨_, _, heq, _⟩ <;>
      cases heq

/-- **Example `ex:suboptimal` (Part 2, `6variants.tex:187-194`)**: Every candidate program
`s ∈ L(gSuboptimal)` fails on the concrete counterexample `[x₀ ↦ 0, x₁ ↦ C + 1]` where
`C = maxSuboptimalConst s`; hence Example `ex:suboptimal` is unrealizable over the full domain. -/
theorem ex_suboptimal_unrealizable : ¬Realizable gSuboptimal Set.univ suboptimalSpec := by
  rintro ⟨s, hs, hspec⟩
  let C := maxSuboptimalConst s
  let σ : State := (State.empty.set 0 0).set 1 ((C + 1 : ℕ) : ℤ)
  obtain ⟨π, hπ, hφ⟩ := hspec σ trivial
  have hσ0 : σ.get 0 = 0 := by
    simp [σ, State.get_set_ne _ (by decide : (0 : ℕ) ≠ 1)]
  have hσ1 : σ.get 1 = ((C + 1 : ℕ) : ℤ) := State.get_set_self _ _ _
  have hbd : π.get 0 ≤ (C : ℤ) :=
    (evalStmt_gSuboptimal_bound_le hs hπ le_rfl (by rw [hσ0]; exact Int.natCast_nonneg _)).1
  have hreq :=
    ((suboptimalSpec_holds_iff σ s π).1 hφ) ⟨hσ0, by rw [hσ1]; exact Int.natCast_nonneg _⟩
  rw [hσ1] at hreq
  omega

/-! ### Theorem `cor:synth-loop-free` & Case-1 Disproof of `Eq:fin-sem-reduce` -/

/-- Loop-free program synthesis `SYNTH_lf` (`cor:synth-loop-free`, `6variants.tex:252-257`). -/
@[expose]
def SYNTH_lf : Problem (RTG × PrimSpec) :=
  fun p ↦ p.1.IsLoopFree ∧ Realizable p.1 Set.univ p.2

/-- The exact formula `Eq:fin-sem-reduce` as written in the proof of `cor:synth-loop-free`
(`6variants.tex:284-286`), reusing the constant output `M = π.get 0` as the step bound of
`Terminate(g, x, M)`. -/
@[expose]
def eqFinSemReduce (g : Stmt) : Prop :=
  ∃ f : Stmt, gConst.mem f ∧
    ∀ x : ℕ, ∃ π : State, EvalStmt f (State.initNat x) π ∧
      (x < (π.get 0).toNat ∨ (execStmt (π.get 0).toNat g (State.initNat x)).isSome = false)

/-- **Formalization Note Case-1 Disproof (`Eq:fin-sem-reduce`, `6variants.tex:284-296`)**:
Reusing the output `M = ⟦f⟧(x)` as the step bound of `Terminate(g, x, M)` allows `f := (x₀ := 0)`
(`M = 0`) to satisfy `eqFinSemReduce g` for any program `g` requiring at least `1` step, including
the total program `g := (x₀ := x₀ + 1) ∉ FIN_IMP`. -/
theorem counterexample_eq_fin_sem_reduce :
    eqFinSemReduce (.assign 0 (.add (.var 0) .one)) ∧
      ¬FIN_IMP (.assign 0 (.add (.var 0) .one)) := by
  constructor
  · refine ⟨.assign 0 .zero, mem_gConst_ofNat 0, fun x ↦ ?_⟩
    refine ⟨(State.initNat x).set 0 0, EvalStmt.assign 0 .zero _, ?_⟩
    right
    simp
  · intro hfin
    obtain ⟨b, hb⟩ := (fin_imp_iff_bddAbove _).1 hfin
    have hhalt : ImpHalts (.assign 0 (.add (.var 0) .one)) (b + 1) :=
      ⟨_, EvalStmt.assign 0 (.add (.var 0) .one) (State.initNat (b + 1))⟩
    have := hb (b + 1) hhalt
    omega

/-- `SYNTH_lf` lies in $\Sigma_2^0$ (`cor:synth-loop-free`, `6variants.tex:259-268`). -/
theorem inSigma_two_synth_lf : InSigma 2 SYNTH_lf := by
  let chk : ((RTG × PrimSpec) × ℕ) × ℕ → Bool := fun p ↦
    let G := p.1.1.1
    let φ := p.1.1.2
    let f : Stmt := ofNat Stmt p.1.2
    let σ : State := decodeState p.2
    let π : State := (execStmt f.depth f σ).getD σ
    G.isLoopFreeBool && G.memBool f && φ.evalBool σ f π
  have hchk : Computable chk := by
    have hG : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hφ : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hf : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ ofNat Stmt p.1.2) :=
      (Primrec.ofNat (α := Stmt)).comp (Primrec.snd.comp Primrec.fst)
    have hσ : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ decodeState p.2) :=
      primrec_decodeState.comp Primrec.snd
    have hπ : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦
        (execStmt (ofNat Stmt p.1.2).depth (ofNat Stmt p.1.2) (decodeState p.2)).getD
          (decodeState p.2)) :=
      Primrec.option_getD.comp
        (primrec_execStmt.comp ((primrec_stmt_depth.comp hf).pair (hf.pair hσ))) hσ
    have hlf := primrec_rtg_isLoopFreeBool.comp hG
    have hmem := primrec_rtg_memBool.comp hG hf
    have hspec := computable_primSpec_evalBool.comp (((hφ.pair hσ).pair (hf.pair hπ)).to_comp)
    exact Primrec.and.to_comp.comp (Primrec.and.comp hlf hmem).to_comp hspec
  have hsig0 : InSigma 0 (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ chk p = true) :=
    isSigma_zero_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun _ ↦ Iff.rfl⟩
  have hpi1 : InPi 1 (fun q : (RTG × PrimSpec) × ℕ ↦ ∀ σCode : ℕ, chk (q, σCode) = true) :=
    isPi_succ_iff.2 ⟨_, hsig0, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨_, hpi1, fun ⟨G, φ⟩ ↦ ?_⟩
  constructor
  · rintro ⟨hG_lf, f, hG_mem, hf⟩
    refine ⟨encode f, fun σCode ↦ ?_⟩
    have hflf : f.IsLoopFree := isLoopFree_of_derivesStmt hG_lf hG_mem
    obtain ⟨π, hπ_eval, hφ⟩ := hf (decodeState σCode) trivial
    have hπ_eq : π = evalLoopFree f (decodeState σCode) :=
      (evalStmt_iff_evalLoopFree hflf _ _).1 hπ_eval
    subst hπ_eq
    have hex : execStmt f.depth f (decodeState σCode) =
        some (evalLoopFree f (decodeState σCode)) :=
      execStmt_depth_of_isLoopFree hflf _
    have hlfB : G.isLoopFreeBool = true := G.isLoopFreeBool_eq_true_iff.2 hG_lf
    have hmemB : G.memBool f = true := hG_mem
    simp [chk, hlfB, hmemB, hex, PrimSpec.evalBool_eq_true_iff, hφ]
  · rintro ⟨fCode, hf⟩
    have h0 := hf 0
    simp only [chk, Bool.and_eq_true] at h0
    have hG_lf : G.IsLoopFree := G.isLoopFreeBool_eq_true_iff.1 h0.1.1
    have hG_mem : G.mem (ofNat Stmt fCode) := h0.1.2
    have hflf : (ofNat Stmt fCode).IsLoopFree := isLoopFree_of_derivesStmt hG_lf hG_mem
    refine ⟨hG_lf, ofNat Stmt fCode, hG_mem, fun σ _ ↦ ?_⟩
    have hσ := hf (encode σ)
    have hex : execStmt (ofNat Stmt fCode).depth (ofNat Stmt fCode) σ =
        some (evalLoopFree (ofNat Stmt fCode) σ) :=
      execStmt_depth_of_isLoopFree hflf σ
    simp only [chk, decodeState_encode, hex, Option.getD_some, Bool.and_eq_true,
      PrimSpec.evalBool_eq_true_iff] at hσ
    exact ⟨evalLoopFree (ofNat Stmt fCode) σ, evalStmt_evalLoopFree hflf σ, hσ.2⟩

/-- Repaired primitive-recursive predicate for reducing `FIN_IMP` to `SYNTH_lf` and `SYNTH_part`
(`6variants.tex:284-305`): quantifies independently over input `x = (σ.get 0).toNat.unpair.1` and
step bound `t = (σ.get 0).toNat.unpair.2`, requiring `x < M ∨ ¬Terminate(g, x, t)`. -/
private def finRepairedSpecPred (g : Stmt) (p : State × (Stmt × State)) : Bool :=
  let σ := p.1
  let π := p.2.2
  let xt := (σ.get 0).toNat
  let x := xt.unpair.1
  let t := xt.unpair.2
  let M := (π.get 0).toNat
  decide (x < M) || !(execStmt t g (State.initNat x)).isSome

private theorem primrec_finRepairedSpecPred : Primrec₂ finRepairedSpecPred := by
  have hg : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.1) := Primrec.fst
  have hσ : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hπ : Primrec (fun u : Stmt × (State × (Stmt × State)) ↦ u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hxt := primrec_int_toNat.comp (primrec_state_get.comp hσ (Primrec.const 0))
  have hx := Primrec.fst.comp (Primrec.unpair.comp hxt)
  have ht := Primrec.snd.comp (Primrec.unpair.comp hxt)
  have hM := primrec_int_toNat.comp (primrec_state_get.comp hπ (Primrec.const 0))
  have hlt := (Primrec.nat_lt.comp hx hM).decide
  have hnot := Primrec.not.comp <| Primrec.option_isSome.comp
    (primrec_execStmt.comp (ht.pair (hg.pair (primrec_state_initNat.comp hx))))
  exact Primrec.or.comp hlt hnot

private theorem exists_fin_to_gConst :
    ∃ F : Stmt → PrimSpec, Computable F ∧
      ∀ g, FIN_IMP g ↔ Realizable gConst Set.univ (F g) := by
  obtain ⟨F, hF_prim, hF_spec⟩ := PrimCode.exists_primrec_family primrec_finRepairedSpecPred
  refine ⟨fun g ↦ ⟨F g⟩, (primrec_primSpec_mk.comp hF_prim).to_comp, fun g ↦ ?_⟩
  have hholds : ∀ σ f π, (⟨F g⟩ : PrimSpec).holds σ f π ↔
      finRepairedSpecPred g (σ, f, π) = true := fun σ f π ↦ by
    simpa [PrimSpec.holds_iff, encode_prod_val] using hF_spec g (σ, f, π)
  constructor
  · intro hg
    rw [fin_imp_iff_bddAbove] at hg
    obtain ⟨b, hb⟩ := hg
    let M := b + 1
    refine ⟨.assign 0 (AExp.ofNat M), mem_gConst_ofNat M, fun σ _ ↦ ?_⟩
    refine ⟨σ.set 0 (M : ℤ), by simpa [evalAExp_ofNat] using EvalStmt.assign 0 (AExp.ofNat M) σ, ?_⟩
    rw [hholds]
    simp only [finRepairedSpecPred, State.get_set_self, Int.toNat_natCast, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    by_cases hlt : (σ.get 0).toNat.unpair.1 < M
    · exact Or.inl hlt
    · right
      cases hex : execStmt (σ.get 0).toNat.unpair.2 g (State.initNat (σ.get 0).toNat.unpair.1) with
      | none => rfl
      | some πg =>
        have := hb _ ⟨πg, evalStmt_iff_exists_execStmt.2 ⟨_, hex⟩⟩; omega
  · rintro ⟨f, hf_mem, hf⟩
    obtain ⟨M, hM⟩ := exists_const_of_mem_gConst hf_mem
    rw [fin_imp_iff_bddAbove]
    refine ⟨M, fun x hhalt ↦ ?_⟩
    obtain ⟨πg, hπg⟩ := hhalt
    obtain ⟨t, ht⟩ := evalStmt_iff_exists_execStmt.1 hπg
    obtain ⟨π, hπ_eval, hφ⟩ := hf (State.initNat (Nat.pair x t)) trivial
    have hπ_eq : π = (State.initNat (Nat.pair x t)).set 0 (M : ℤ) :=
      evalStmt_deterministic hπ_eval (hM _)
    subst hπ_eq
    rw [hholds] at hφ
    simp only [finRepairedSpecPred, State.get_initNat, State.get_set_self, Int.toNat_natCast,
      Nat.unpair_pair, ht, Option.isSome_some, Bool.not_true, Bool.or_false,
      decide_eq_true_eq] at hφ
    omega

/-- **Repaired reduction `FIN_IMP ≤ₘ SYNTH_lf`** (over the loop-free constant grammar `gConst`). -/
theorem manyOneReducible_fin_synth_lf : ManyOneReducible FIN_IMP SYNTH_lf := by
  obtain ⟨F, hF_comp, hF_iff⟩ := exists_fin_to_gConst
  refine ⟨fun g ↦ (gConst, F g), (Computable.const gConst).pair hF_comp, fun g ↦ ?_⟩
  simp only [SYNTH_lf, isLoopFree_gConst, true_and]
  exact hF_iff g

/-- **Theorem `cor:synth-loop-free` (`6variants.tex:252-257`)**: Program synthesis over
loop-free grammars (`SYNTH_lf`) is $\Sigma_2^0$-complete. -/
theorem sigmaComplete_two_synth_lf : SigmaComplete 2 SYNTH_lf :=
  ⟨inSigma_two_synth_lf, fun _ hQ ↦
    (sigmaComplete_two_fin_imp.2 _ hQ).trans manyOneReducible_fin_synth_lf⟩

/-- Loop-free generalization decision problem `GEN_lf` (`cor:generalizability` on loop-free
grammars): IS $\Sigma_2^0$-complete. -/
@[expose]
def GEN_lf : Problem (((RTG × PrimSpec) × List State) × Stmt) :=
  fun p ↦ p.1.1.1.IsLoopFree ∧ IsSolution p.1.1.1 {σ | σ ∈ p.1.2} p.1.1.2 p.2 ∧
    Realizable p.1.1.1 Set.univ p.1.1.2

/-- Loop-free generalization `GEN_lf` is $\Sigma_2^0$-complete. -/
theorem sigmaComplete_two_gen_lf : SigmaComplete 2 GEN_lf := by
  constructor
  · have h1 : InSigma 2 (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦
        SYNTH_lf p.1.1) :=
      inSigma_two_synth_lf.preimage
        ((Computable.fst.comp Computable.fst) |> computableIn_empty_iff.2)
    have h2 : InSigma 0 (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦
        p.1.1.1.IsLoopFree ∧ IsSolution p.1.1.1 {σ | σ ∈ p.1.2} p.1.1.2 p.2) := by
      let chk : ((RTG × PrimSpec) × List State) × Stmt → Bool := fun p ↦
        let G := p.1.1.1
        let φ := p.1.1.2
        let d := p.1.2
        let f := p.2
        G.isLoopFreeBool && G.memBool f &&
          d.all fun σ ↦ φ.evalBool σ f ((execStmt f.depth f σ).getD σ)
      have hchk : Computable chk := by
        have hG : Primrec (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦ p.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
        have hd : Primrec (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦ p.1.2) :=
          Primrec.snd.comp Primrec.fst
        have hf : Primrec (fun p : ((RTG × PrimSpec) × List State) × Stmt ↦ p.2) :=
          Primrec.snd
        have hlf := (primrec_rtg_isLoopFreeBool.comp hG).to_comp
        have hmem := (primrec_rtg_memBool.comp hG hf).to_comp
        have hitem : Computable₂ (fun (p : ((RTG × PrimSpec) × List State) × Stmt) (σ : State) ↦
            p.1.1.2.evalBool σ p.2 ((execStmt p.2.depth p.2 σ).getD σ)) := by
          have hφ' : Primrec (fun u : (((RTG × PrimSpec) × List State) × Stmt) × State ↦
              u.1.1.1.2) :=
            Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          have hf' : Primrec (fun u : (((RTG × PrimSpec) × List State) × Stmt) × State ↦ u.1.2) :=
            Primrec.snd.comp Primrec.fst
          have hσ' : Primrec (fun u : (((RTG × PrimSpec) × List State) × Stmt) × State ↦ u.2) :=
            Primrec.snd
          have hπ : Primrec (fun u : (((RTG × PrimSpec) × List State) × Stmt) × State ↦
              (execStmt u.1.2.depth u.1.2 u.2).getD u.2) :=
            Primrec.option_getD.comp
              (primrec_execStmt.comp ((primrec_stmt_depth.comp hf').pair (hf'.pair hσ'))) hσ'
          exact (computable_primSpec_evalBool.comp
            (((hφ'.pair hσ').pair (hf'.pair hπ)).to_comp)).of_eq fun _ ↦ rfl
        exact Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp hlf hmem) (computable_list_all hd.to_comp hitem)
      refine isSigma_zero_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun ⟨⟨⟨G, φ⟩, d⟩, f⟩ ↦ ?_⟩
      simp only [chk, Bool.and_eq_true, RTG.isLoopFreeBool_eq_true_iff, List.all_eq_true,
        PrimSpec.evalBool_eq_true_iff, IsSolution]
      constructor
      · rintro ⟨⟨hG_lf, hG_mem⟩, hall⟩
        have hflf := isLoopFree_of_derivesStmt hG_lf hG_mem
        refine ⟨hG_lf, hG_mem, fun σ hσ ↦ ?_⟩
        have h := hall σ hσ
        rw [execStmt_depth_of_isLoopFree hflf σ, Option.getD_some] at h
        exact ⟨evalLoopFree f σ, evalStmt_evalLoopFree hflf σ, h⟩
      · rintro ⟨hG_lf, hG_mem, hf⟩
        have hflf := isLoopFree_of_derivesStmt hG_lf hG_mem
        refine ⟨⟨hG_lf, hG_mem⟩, fun σ hσ ↦ ?_⟩
        obtain ⟨π, hπ, hφ⟩ := hf σ hσ
        have hπ_eq := (evalStmt_iff_evalLoopFree hflf _ _).1 hπ
        subst hπ_eq
        simpa [execStmt_depth_of_isLoopFree hflf σ] using hφ
    exact ((h2.of_le (by decide : 0 ≤ 2)).and h1).of_eq fun p ↦ by
      simp only [GEN_lf, SYNTH_lf]; tauto
  · intro Q hQ
    obtain ⟨F, hF_comp, hF_iff⟩ := exists_fin_to_gConst
    have hred : ManyOneReducible FIN_IMP GEN_lf := by
      refine ⟨fun g ↦ (((gConst, F g), []), Stmt.assign 0 .zero),
        ((((Computable.const gConst).pair hF_comp).pair
          (Computable.const [])).pair (Computable.const (Stmt.assign 0 .zero))), fun g ↦ ?_⟩
      have hsol_empty : IsSolution gConst {σ | σ ∈ ([] : List State)} (F g) (.assign 0 .zero) :=
        ⟨mem_gConst_ofNat 0, fun _ h ↦ absurd h List.not_mem_nil⟩
      simp only [GEN_lf, isLoopFree_gConst, hsol_empty, true_and]
      exact hF_iff g
    exact (sigmaComplete_two_fin_imp.2 Q hQ).trans hred

/-! ### Corollary `cor:synth-partial`: Synthesis modulo partial correctness -/

/-- Partial-correctness realizability (`cor:synth-partial`, `6variants.tex:344-357`):
`f ∈ L(G)` satisfies `φ(σ, f, π)` whenever `f` terminates on `σ ∈ D` with output `π`. -/
@[expose]
def RealizablePartial (G : RTG) (D : Set State) (φ : PrimSpec) : Prop :=
  ∃ f : Stmt, G.mem f ∧ ∀ σ ∈ D, ∀ π : State, EvalStmt f σ π → φ.holds σ f π

/-- Partial-correctness synthesis `SYNTH_part` (`cor:synth-partial`, `6variants.tex:344-350`). -/
@[expose]
def SYNTH_part : Problem (RTG × PrimSpec) :=
  fun p ↦ RealizablePartial p.1 Set.univ p.2

/-- `SYNTH_part` lies in $\Sigma_2^0$ (`cor:synth-partial`, `6variants.tex:352-360`). -/
theorem inSigma_two_synth_part : InSigma 2 SYNTH_part := by
  let chk : ((RTG × PrimSpec) × ℕ) × ℕ → Bool := fun p ↦
    let G := p.1.1.1
    let φ := p.1.1.2
    let f : Stmt := ofNat Stmt p.1.2
    let σ : State := decodeState p.2.unpair.1
    let π : State := decodeState p.2.unpair.2.unpair.1
    let av := p.2.unpair.2.unpair.2.unpair.1
    let bv := p.2.unpair.2.unpair.2.unpair.2
    G.memBool f && (!checkSemBeta f σ π av bv || φ.evalBool σ f π)
  have hchk : Computable chk := by
    have hG : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hφ : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hf : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ ofNat Stmt p.1.2) :=
      (Primrec.ofNat (α := Stmt)).comp (Primrec.snd.comp Primrec.fst)
    have hσ : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ decodeState p.2.unpair.1) :=
      primrec_decodeState.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hu2 : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ p.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hπ : Primrec (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦
        decodeState p.2.unpair.2.unpair.1) :=
      primrec_decodeState.comp (Primrec.fst.comp (Primrec.unpair.comp hu2))
    have hu3 := Primrec.snd.comp (Primrec.unpair.comp hu2)
    have hav := Primrec.fst.comp (Primrec.unpair.comp hu3)
    have hbv := Primrec.snd.comp (Primrec.unpair.comp hu3)
    have hmem := primrec_rtg_memBool.comp hG hf
    have hsem := primrec_checkSemBeta.comp (((hf.pair hσ).pair hπ).pair (hav.pair hbv))
    have hspec := computable_primSpec_evalBool.comp (((hφ.pair hσ).pair (hf.pair hπ)).to_comp)
    exact Primrec.and.to_comp.comp
      hmem.to_comp (Primrec.or.to_comp.comp (Primrec.not.comp hsem).to_comp hspec)
  have hsig0 : InSigma 0 (fun p : ((RTG × PrimSpec) × ℕ) × ℕ ↦ chk p = true) :=
    isSigma_zero_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun _ ↦ Iff.rfl⟩
  have hpi1 : InPi 1 (fun q : (RTG × PrimSpec) × ℕ ↦ ∀ w : ℕ, chk (q, w) = true) :=
    isPi_succ_iff.2 ⟨_, hsig0, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨_, hpi1, fun ⟨G, φ⟩ ↦ ?_⟩
  constructor
  · rintro ⟨f, hG, hf⟩
    refine ⟨encode f, fun w ↦ ?_⟩
    have hmemB : G.memBool f = true := hG
    simp only [chk, ofNat_encode, hmemB, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
      PrimSpec.evalBool_eq_true_iff]
    by_cases hsem : checkSemBeta f (decodeState w.unpair.1) (decodeState w.unpair.2.unpair.1)
        w.unpair.2.unpair.2.unpair.1 w.unpair.2.unpair.2.unpair.2 = true
    · right
      exact hf _ trivial _ ((evalStmt_iff_exists_checkSemBeta _ _ _).2 ⟨_, _, hsem⟩)
    · exact Or.inl (Bool.eq_false_iff.2 hsem)
  · rintro ⟨fCode, hf⟩
    have h0 := hf 0
    simp only [chk, Bool.and_eq_true] at h0
    refine ⟨ofNat Stmt fCode, h0.1, fun σ _ π hπ ↦ ?_⟩
    obtain ⟨av, bv, hsem⟩ := (evalStmt_iff_exists_checkSemBeta _ _ _).1 hπ
    have hw := hf (Nat.pair (encode σ) (Nat.pair (encode π) (Nat.pair av bv)))
    simp only [chk, Nat.unpair_pair, decodeState_encode, hsem, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, PrimSpec.evalBool_eq_true_iff] at hw
    exact hw.2

/-- **Corollary `cor:synth-partial` (`6variants.tex:344-369`)**: Partial-correctness synthesis
`SYNTH_part` over variable grammars is $\Sigma_2^0$-complete. -/
theorem sigmaComplete_two_synth_part : SigmaComplete 2 SYNTH_part := by
  refine ⟨inSigma_two_synth_part, fun Q hQ ↦ ?_⟩
  obtain ⟨F, hF_comp, hF_iff⟩ := exists_fin_to_gConst
  have hred : ManyOneReducible FIN_IMP SYNTH_part := by
    refine ⟨fun g ↦ (gConst, F g), (Computable.const gConst).pair hF_comp, fun g ↦ ?_⟩
    rw [hF_iff g, SYNTH_part, realizable_iff, RealizablePartial]
    refine exists_congr fun f ↦ and_congr_right fun hfm ↦ ?_
    obtain ⟨M, hM⟩ := exists_const_of_mem_gConst hfm
    constructor
    · intro hf σ _ π hπ
      obtain ⟨π', hπ', hφ⟩ := hf σ trivial
      exact evalStmt_deterministic hπ hπ' ▸ hφ
    · intro hf σ _
      exact ⟨σ.set 0 (M : ℤ), hM σ, hf σ trivial _ (hM σ)⟩
  exact (sigmaComplete_two_fin_imp.2 Q hQ).trans hred

/-- Remark on `cor:synth-partial`: on the fixed full grammar `gImp`, partial-correctness
synthesis is vacuously realizable for every specification `φ` via the diverging loop
`while true do noop`. -/
theorem synth_part_gImp_trivial (φ : PrimSpec) : RealizablePartial gImp Set.univ φ := by
  refine ⟨.whileDo .tt Stmt.noop, mem_gImp _, fun σ _ π hπ ↦ ?_⟩
  exfalso
  suffices ∀ s σ π, EvalStmt s σ π → s ≠ .whileDo .tt Stmt.noop from this _ σ π hπ rfl
  intro s σ π hev
  induction hev with
  | assign _ _ _ => intro h; cases h
  | seq _ _ _ _ => intro h; cases h
  | ifTrue _ _ _ => intro h; cases h
  | ifFalse _ => intro h; cases h
  | whileFalse hb =>
    intro h; cases h
    simp at hb
  | whileTrue _ _ _ _ ih2 =>
    intro h; exact ih2 h

end Papers.arxiv_2405_16997
