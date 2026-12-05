module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Gadgets
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# General Hardness Reductions (`lem:marcin-after-bodirsky-et-al`)

Polynomial-time reductions and hardness proofs for Section 3
(Lemma `lem:marcin-after-bodirsky-et-al`, `main.tex:225-284`) of `arXiv:2408.13840`.

## Main results

* `Papers.arxiv_2408_13840.npHard_MC_of_breaksAnd`: breaking `∧` implies `MC(B)` is `NP`-hard
  (`lem:marcin-after-bodirsky-et-al`, bullet 1).
* `Papers.arxiv_2408_13840.coNPHard_MC_of_breaksOr`: breaking `∨` implies `MC(B)` is
  `coNP`-hard (`lem:marcin-after-bodirsky-et-al`, bullet 2).
* `Papers.arxiv_2408_13840.pspaceHard_MC_of_breaksAnd_breaksOr`: breaking both `∧` and `∨`
  implies `MC(B)` is `PSPACE`-hard (`lem:marcin-after-bodirsky-et-al`, bullet 3).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

section PolyTimeReductions

variable {L : Language.{0, 0}} (v : Vocabulary L)

private theorem polyTime_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext hfg
  rwa [← heq]

private theorem polyTime_of_tokens {α : Type} {encIn : α ↪ List Bool} {f : α → PEFSentence L}
    (ht : ComputableInPolyTime (fun x => (f x).formula.tokens v) encIn (encList encPEFToken)) :
    ComputableInPolyTime f encIn (encPEFSentence v) :=
  (ComputableInPolyTime.of_eq (encIn := encList encPEFToken) (encOut := encBits)
    (f := fun ts => encList encPEFToken ts) fun _ => rfl) |> fun _ => by
      obtain ⟨t, s, htB, hsB, k, St, hfin, tm, htm⟩ := ht
      exact ⟨t, s, htB, hsB, k, St, hfin, tm, htm⟩

/-! ### Explicit reductions from `SAT` and `TQBFCNF` -/

private theorem closed_left_of_and {qs : List (QKind × ℕ)} {φ₁ φ₂ : PEFFormula L}
    (hcl : (applyPrefix qs (φ₁.and φ₂)).Closed) : (applyPrefix qs φ₁).Closed := by
  rw [closed_applyPrefix_iff] at hcl ⊢
  exact fun x hx => hcl x (Finset.mem_union_left _ hx)

/-- Polynomial-time reduction from `SAT` (`CNF ℕ`) to `PEFSentence L` using an `∧`-breaking
gadget `(qsE, φ₁, φ₂)`. Works simultaneously for both single-structure `MC(B)` and promise pairs
`PMC(A, B)`. -/
def reduceSATOfGadget (qsE : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L)
    (hclE : (applyPrefix qsE (φ₁.and φ₂)).Closed) (M : CNF ℕ) : PEFSentence L :=
  let trueSent : PEFSentence L := ⟨applyPrefix qsE φ₁, closed_left_of_and hclE⟩
  let falseSent : PEFSentence L := ⟨applyPrefix qsE (φ₁.and φ₂), hclE⟩
  if hEmpty : M.any List.isEmpty then falseSent
  else if hNil : M.isEmpty then trueSent
  else
    let qlist := M.vars.map fun x => (true, x)
    ⟨buildGadgetFormula (gadgetWidth qsE qsE φ₁ φ₂ φ₁ φ₂) qsE qsE φ₁ φ₂ φ₁ φ₂ qlist M, by
      apply closed_buildGadgetFormula hclE
      · rw [closed_applyPrefix_iff] at hclE ⊢
        simpa using hclE
      · simpa [List.isEmpty_eq_false_iff] using hNil
      · intro c hc
        have := List.any_eq_false.mp (Bool.eq_false_iff.mpr hEmpty) c hc
        simpa [List.isEmpty_eq_false_iff] using this
      · intro c hc l hl
        simp only [qlist, List.map_map, Function.comp_def]
        rw [List.map_id'']
        · exact CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
        · intro _; rfl⟩

theorem computableInPolyTime_reduceSATOfGadget (qsE : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L)
    (hclE : (applyPrefix qsE (φ₁.and φ₂)).Closed) :
    ComputableInPolyTime (reduceSATOfGadget qsE φ₁ φ₂ hclE) encCNF (encPEFSentence v) := by
  set K := gadgetWidth qsE qsE φ₁ φ₂ φ₁ φ₂
  have hq : ComputableInPolyTime (fun M : CNF ℕ => M.vars.map fun x => (true, x))
      (encCNFOver encNat) (encList (encPair encBool encNat)) := by
    have hv := CNF.computableInPolyTime_vars encNat
    have hp : ComputableInPolyTime (fun p : Bool × ℕ => (true, p.2))
        (encPair encBool encNat) (encPair encBool encNat) :=
      (ComputableInPolyTime.const true).prod (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.mapWith hp (ComputableInPolyTime.const false) hv
  have hbuild := (computableInPolyTime_tokens_buildGadgetFormula v K qsE qsE φ₁ φ₂ φ₁ φ₂).comp
    (hq.prod ComputableInPolyTime.id')
  have hEmpty : ComputableInPolyTime (fun M : CNF ℕ => M.any List.isEmpty)
      (encCNFOver encNat) encBool :=
    ComputableInPolyTime.anyWithEncoding (encA := encClause encNat) (encL := encCNFOver encNat)
      ((ComputableInPolyTime.listIsEmpty' _).comp (ComputableInPolyTime.snd encBool _))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  have hNil : ComputableInPolyTime (fun M : CNF ℕ => M.isEmpty) (encCNFOver encNat) encBool :=
    ComputableInPolyTime.listIsEmpty' _
  have htoks := hEmpty.ite (ComputableInPolyTime.const ((applyPrefix qsE (φ₁.and φ₂)).tokens v))
    (hNil.ite (ComputableInPolyTime.const ((applyPrefix qsE φ₁).tokens v)) hbuild)
  refine polyTime_of_tokens v (polyTime_congr htoks fun M => ?_)
  unfold reduceSATOfGadget
  by_cases he : M.any List.isEmpty = true <;> by_cases hn : M.isEmpty = true <;>
    simp_all [K]

theorem reduceSATOfGadget_models_of_mem_SAT {A : Type*} [L.Structure A]
    {qsE : List (QKind × ℕ)} {φ₁ φ₂ : PEFFormula L}
    (hE : FormulaBreaksAnd L A qsE φ₁ φ₂) {M : CNF ℕ} (hM : M ∈ SAT) :
    reduceSATOfGadget qsE φ₁ φ₂ hE.1 M ∈ MC L A := by
  unfold reduceSATOfGadget
  obtain ⟨σ, hσ⟩ := hM
  have hEmpty : M.any List.isEmpty = false := by
    rw [List.any_eq_false]
    intro c hc
    have hce : c.eval σ = true := (List.all_eq_true.mp hσ) c hc
    cases c with
    | nil => simp [Clause.eval] at hce
    | cons _ _ => simp [List.isEmpty]
  simp only [hEmpty, Bool.false_eq_true, ↓reduceDIte]
  split_ifs with hNil
  · exact hE.2.2.1
  · have hMne : M ≠ [] := by simpa [List.isEmpty_eq_false_iff] using hNil
    have hCne : ∀ c ∈ M, c ≠ [] := fun c hc => by
      have := List.any_eq_false.mp hEmpty c hc
      simpa [List.isEmpty_eq_false_iff] using this
    have hcl : ∀ c ∈ M, ∀ l ∈ c, l.1 ∈ (M.vars.map fun x => (true, x)).map Prod.snd := by
      intro c hc l hl
      rw [List.map_map]
      simpa [Function.comp_def] using CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
    have heval : evalQList (M.vars.map fun x => (true, x)) (fun _ => false) M := by
      have hgen : ∀ (vs : List ℕ) (τ : ℕ → Bool),
          (∀ x ∈ M.vars, x ∉ vs → τ x = σ x) →
          evalQList (vs.map fun x => (true, x)) τ M := by
        intro vs
        induction vs with
        | nil =>
          intro τ hτ
          simp only [List.map_nil, evalQList_nil]
          rw [← hσ]
          apply CNF.eval_congr
          intro x hx
          exact hτ x hx (by simp)
        | cons x vs ih =>
          intro τ hτ
          simp only [List.map_cons, evalQList_cons_true]
          refine ⟨σ x, ih (Function.update τ x (σ x)) fun y hy hny => ?_⟩
          by_cases hyx : y = x
          · subst hyx; simp
          · rw [Function.update_of_ne hyx]
            exact hτ y hy (by simp [hyx, hny])
      exact hgen M.vars (fun _ => false) fun _ h1 h2 => absurd h1 h2
    exact buildGadgetFormula_models_of_evalQList (fun _ => hE)
      (fun ⟨_, hx⟩ => by simp at hx) hMne hCne hcl heval

theorem reduceSATOfGadget_notMem_of_notMem_SAT {B : Type*} [Nonempty B] [L.Structure B]
    {qsE : List (QKind × ℕ)} {φ₁ φ₂ : PEFFormula L}
    (hE : FormulaBreaksAnd L B qsE φ₁ φ₂) {M : CNF ℕ} (hM : M ∉ SAT) :
    reduceSATOfGadget qsE φ₁ φ₂ hE.1 M ∉ MC L B := by
  unfold reduceSATOfGadget
  split_ifs with hEmpty hNil
  · exact hE.2.1
  · exfalso
    apply hM
    refine ⟨fun _ => false, ?_⟩
    have hMn : M = [] := List.isEmpty_iff.mp hNil
    simp [hMn, CNF.eval]
  · have hMne : M ≠ [] := by simpa [List.isEmpty_eq_false_iff] using hNil
    have hCne : ∀ c ∈ M, c ≠ [] := fun c hc => by
      have := List.any_eq_false.mp (Bool.eq_false_iff.mpr hEmpty) c hc
      simpa [List.isEmpty_eq_false_iff] using this
    have hcl : ∀ c ∈ M, ∀ l ∈ c, l.1 ∈ (M.vars.map fun x => (true, x)).map Prod.snd := by
      intro c hc l hl
      rw [List.map_map]
      simpa [Function.comp_def] using CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
    have hnoteval : ¬ evalQList (M.vars.map fun x => (true, x)) (fun _ => false) M := by
      intro hev
      apply hM
      have hgen : ∀ (vs : List ℕ) (τ : ℕ → Bool),
          evalQList (vs.map fun x => (true, x)) τ M → ∃ σ, M.eval σ = true := by
        intro vs
        induction vs with
        | nil => intro τ h; exact ⟨τ, h⟩
        | cons x vs ih =>
          intro τ ⟨b, hb⟩
          exact ih (Function.update τ x b) hb
      exact hgen M.vars (fun _ => false) hev
    exact not_models_buildGadgetFormula_of_not_evalQList (fun _ => hE)
      (fun ⟨_, hx⟩ => by simp at hx) hMne hCne hcl hnoteval

/-- Polynomial-time reduction from `TQBFCNF` (`PrenexCNF`) to `PEFSentence L` using an
`∧`-breaking gadget `(qsE, φ₁, φ₂)` and an `∨`-breaking gadget `(qsU, ψ₁, ψ₂)`. -/
def reduceTQBFOfGadgets (qsE qsU : List (QKind × ℕ)) (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L)
    (hclE : (applyPrefix qsE (φ₁.and φ₂)).Closed)
    (hclU : (applyPrefix qsU (ψ₁.or ψ₂)).Closed) (x : PrenexCNF) : PEFSentence L :=
  let trueSent : PEFSentence L := ⟨applyPrefix qsE φ₁, closed_left_of_and hclE⟩
  let falseSent : PEFSentence L := ⟨applyPrefix qsE (φ₁.and φ₂), hclE⟩
  let qlist := roundsToQList x.rounds
  let rvars := qlist.map Prod.snd
  if hClosed : !(x.matrix.all fun c => c.all fun l => decide (l.1 ∈ rvars)) then falseSent
  else if hEmpty : x.matrix.any List.isEmpty then falseSent
  else if hNil : x.matrix.isEmpty then trueSent
  else
    ⟨buildGadgetFormula (gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂) qsE qsU φ₁ φ₂ ψ₁ ψ₂ qlist x.matrix, by
      apply closed_buildGadgetFormula hclE hclU
      · simpa [List.isEmpty_eq_false_iff] using hNil
      · intro c hc
        have := List.any_eq_false.mp (Bool.eq_false_iff.mpr hEmpty) c hc
        simpa [List.isEmpty_eq_false_iff] using this
      · intro c hc l hl
        have hC := Bool.eq_false_iff.mpr hClosed
        simp only [Bool.not_eq_false', List.all_eq_true, decide_eq_true_eq] at hC
        exact hC c hc l hl⟩

theorem computableInPolyTime_reduceTQBFOfGadgets (qsE qsU : List (QKind × ℕ))
    (φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L)
    (hclE : (applyPrefix qsE (φ₁.and φ₂)).Closed)
    (hclU : (applyPrefix qsU (ψ₁.or ψ₂)).Closed) :
    ComputableInPolyTime (reduceTQBFOfGadgets qsE qsU φ₁ φ₂ ψ₁ ψ₂ hclE hclU)
      encPrenexCNF (encPEFSentence v) := by
  set K := gadgetWidth qsE qsU φ₁ φ₂ ψ₁ ψ₂
  have hmat : ComputableInPolyTime PrenexCNF.matrix encPrenexCNF (encCNFOver encNat) := by
    change ComputableInPolyTime PrenexCNF.matrix encPrenexCNF encCNF
    fun_prop
  have hq : ComputableInPolyTime (fun x : PrenexCNF => roundsToQList x.rounds)
      encPrenexCNF (encList (encPair encBool encNat)) :=
    computableInPolyTime_roundsToQList
  have hrvars : ComputableInPolyTime (fun x : PrenexCNF => (roundsToQList x.rounds).map Prod.snd)
      encPrenexCNF (encList encNat) := by
    have hf : ComputableInPolyTime (fun p : Bool × (Bool × ℕ) => p.2.2)
        (encPair encBool (encPair encBool encNat)) encNat := by fun_prop
    exact ComputableInPolyTime.mapWith hf (ComputableInPolyTime.const false) hq
  have hclosedChk : ComputableInPolyTime
      (fun x : PrenexCNF =>
        !(x.matrix.all fun c => c.all fun l =>
          decide (l.1 ∈ (roundsToQList x.rounds).map Prod.snd)))
      encPrenexCNF encBool := by
    have hlit : ComputableInPolyTime
        (fun p : List ℕ × (ℕ × Bool) => decide (p.2.1 ∈ p.1))
        (encPair (encList encNat) (encPair encNat encBool)) encBool := by fun_prop
    have hcl : ComputableInPolyTime
        (fun p : List ℕ × Clause ℕ => p.2.all fun l => decide (l.1 ∈ p.1))
        (encPair (encList encNat) (encClause encNat)) encBool :=
      ComputableInPolyTime.allWithEncoding hlit (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    have hall : ComputableInPolyTime
        (fun x : PrenexCNF =>
          x.matrix.all fun c => c.all fun l =>
            decide (l.1 ∈ (roundsToQList x.rounds).map Prod.snd))
        encPrenexCNF encBool :=
      ComputableInPolyTime.allWithEncoding (encA := encClause encNat) (encL := encCNFOver encNat)
        hcl hrvars hmat
    exact ComputableInPolyTime.bool_not.comp hall
  have hEmpty : ComputableInPolyTime (fun x : PrenexCNF => x.matrix.any List.isEmpty)
      encPrenexCNF encBool :=
    ComputableInPolyTime.anyWithEncoding (encA := encClause encNat) (encL := encCNFOver encNat)
      ((ComputableInPolyTime.listIsEmpty' _).comp (ComputableInPolyTime.snd encBool _))
      (ComputableInPolyTime.const false) hmat
  have hNil : ComputableInPolyTime (fun x : PrenexCNF => x.matrix.isEmpty)
      encPrenexCNF encBool :=
    (ComputableInPolyTime.listIsEmpty' _).comp hmat
  have hbuild := (computableInPolyTime_tokens_buildGadgetFormula v K qsE qsU φ₁ φ₂ ψ₁ ψ₂).comp
    (hq.prod hmat)
  have htoks := hclosedChk.ite
    (ComputableInPolyTime.const ((applyPrefix qsE (φ₁.and φ₂)).tokens v))
    (hEmpty.ite (ComputableInPolyTime.const ((applyPrefix qsE (φ₁.and φ₂)).tokens v))
      (hNil.ite (ComputableInPolyTime.const ((applyPrefix qsE φ₁).tokens v)) hbuild))
  refine polyTime_of_tokens v (polyTime_congr htoks fun x => ?_)
  unfold reduceTQBFOfGadgets
  dsimp only [Function.comp_def]
  by_cases hc : (!(x.matrix.all fun c => c.all fun l =>
    decide (l.1 ∈ (roundsToQList x.rounds).map Prod.snd))) = true
  · rw [ite_eq_left hc, dite_eq_left hc]
  · rw [ite_eq_right hc, dite_eq_right hc]
    by_cases he : x.matrix.any List.isEmpty = true
    · simp [he]
    · by_cases hn : x.matrix.isEmpty = true
      · simp [he, hn]
      · simp_all [K]

theorem reduceTQBFOfGadgets_models_of_mem_TQBFCNF {A : Type*} [L.Structure A]
    {qsE qsU : List (QKind × ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L}
    (hE : FormulaBreaksAnd L A qsE φ₁ φ₂) (hU : FormulaBreaksOr L A qsU ψ₁ ψ₂)
    {x : PrenexCNF} (hx : x ∈ TQBFCNF) :
    reduceTQBFOfGadgets qsE qsU φ₁ φ₂ ψ₁ ψ₂ hE.1 hU.1 x ∈ MC L A := by
  rw [mem_TQBFCNF, mem_TQBF] at hx
  obtain ⟨hclosedQBF, hevalQBF⟩ := hx
  rw [QBF.closed_rounds_ofCNF_iff, ← map_snd_roundsToQList] at hclosedQBF
  have hchk : (!(x.matrix.all fun c => c.all fun l =>
      decide (l.1 ∈ (roundsToQList x.rounds).map Prod.snd))) = false := by
    rw [Bool.not_eq_false', List.all_eq_true]
    intro c hc
    rw [List.all_eq_true]
    intro l hl
    exact decide_eq_true (hclosedQBF c hc l hl)
  have hev := (evalQList_roundsToQList x.rounds (fun _ => false) x.matrix).mpr hevalQBF
  unfold reduceTQBFOfGadgets
  dsimp only
  rw [dite_eq_right (by rw [hchk]; decide)]
  by_cases hEmpty : x.matrix.any List.isEmpty = true
  · exfalso
    rw [List.any_eq_true] at hEmpty
    obtain ⟨c, hc, hce⟩ := hEmpty
    have hcnil : c = [] := List.isEmpty_iff.mp hce
    have hfalse : ∀ (ql : List (Bool × ℕ)) (σ : ℕ → Bool), ¬ evalQList ql σ x.matrix := by
      intro ql
      induction ql with
      | nil =>
        intro σ h
        simp only [evalQList_nil, CNF.eval, List.all_eq_true] at h
        have := h c hc
        simp [hcnil, Clause.eval] at this
      | cons q ql ih =>
        rcases q with ⟨_ | _, v⟩
        · intro σ h; exact ih (Function.update σ v false) (h false)
        · intro σ ⟨b, hb⟩; exact ih (Function.update σ v b) hb
    exact hfalse _ _ hev
  · rw [dite_eq_right hEmpty]
    by_cases hNil : x.matrix.isEmpty = true
    · rw [dite_eq_left hNil]
      exact hE.2.2.1
    · rw [dite_eq_right hNil]
      have hMne : x.matrix ≠ [] := by simpa [List.isEmpty_eq_false_iff] using hNil
      have hCne : ∀ c ∈ x.matrix, c ≠ [] := fun c hc => by
        have := List.any_eq_false.mp (Bool.eq_false_iff.mpr hEmpty) c hc
        simpa [List.isEmpty_eq_false_iff] using this
      exact buildGadgetFormula_models_of_evalQList (fun _ => hE) (fun _ => hU) hMne hCne
        hclosedQBF hev

theorem reduceTQBFOfGadgets_notMem_of_notMem_TQBFCNF {B : Type*} [Nonempty B] [L.Structure B]
    {qsE qsU : List (QKind × ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : PEFFormula L}
    (hE : FormulaBreaksAnd L B qsE φ₁ φ₂) (hU : FormulaBreaksOr L B qsU ψ₁ ψ₂)
    {x : PrenexCNF} (hx : x ∉ TQBFCNF) :
    reduceTQBFOfGadgets qsE qsU φ₁ φ₂ ψ₁ ψ₂ hE.1 hU.1 x ∉ MC L B := by
  unfold reduceTQBFOfGadgets
  dsimp only
  by_cases hClosed : (!(x.matrix.all fun c => c.all fun l =>
      decide (l.1 ∈ (roundsToQList x.rounds).map Prod.snd))) = true
  · rw [dite_eq_left hClosed]; exact hE.2.1
  · rw [dite_eq_right hClosed]
    by_cases hEmpty : x.matrix.any List.isEmpty = true
    · rw [dite_eq_left hEmpty]; exact hE.2.1
    · rw [dite_eq_right hEmpty]
      by_cases hNil : x.matrix.isEmpty = true
      · exfalso
        apply hx
        rw [mem_TQBFCNF, mem_TQBF]
        have hMn : x.matrix = [] := List.isEmpty_iff.mp hNil
        constructor
        · rw [QBF.closed_rounds_ofCNF_iff]; simp [hMn]
        · rw [← evalQList_roundsToQList]
          have htrue : ∀ (ql : List (Bool × ℕ)) (σ : ℕ → Bool), evalQList ql σ [] := by
            intro ql
            induction ql with
            | nil => intro σ; simp [CNF.eval]
            | cons q ql ih =>
              rcases q with ⟨_ | _, v⟩
              · intro σ b; exact ih _
              · intro σ; exact ⟨false, ih _⟩
          simpa [hMn] using htrue (roundsToQList x.rounds) (fun _ => false)
      · rw [dite_eq_right hNil]
        have hclosedQBF : ∀ c ∈ x.matrix, ∀ l ∈ c,
            l.1 ∈ (roundsToQList x.rounds).map Prod.snd := by
          have hC := Bool.eq_false_iff.mpr hClosed
          simp only [Bool.not_eq_false', List.all_eq_true, decide_eq_true_eq] at hC
          exact hC
        have hMne : x.matrix ≠ [] := by simpa [List.isEmpty_eq_false_iff] using hNil
        have hCne : ∀ c ∈ x.matrix, c ≠ [] := fun c hc => by
          have := List.any_eq_false.mp (Bool.eq_false_iff.mpr hEmpty) c hc
          simpa [List.isEmpty_eq_false_iff] using this
        have hnoteval : ¬ evalQList (roundsToQList x.rounds) (fun _ => false) x.matrix := by
          intro hev
          apply hx
          rw [mem_TQBFCNF, mem_TQBF]
          refine ⟨?_, (evalQList_roundsToQList x.rounds (fun _ => false) x.matrix).mp hev⟩
          rw [QBF.closed_rounds_ofCNF_iff, ← map_snd_roundsToQList]
          exact hclosedQBF
        exact not_models_buildGadgetFormula_of_not_evalQList (fun _ => hE) (fun _ => hU)
          hMne hCne hclosedQBF hnoteval

end PolyTimeReductions

/-! ### Lemma `lem:marcin-after-bodirsky-et-al` (`main.tex:225-233`) -/

section MainHardness

variable {L : Language.{0, 0}} (v : Vocabulary L) {B : Type*} [Nonempty B] [L.Structure B]

/-- `lem:marcin-after-bodirsky-et-al` (bullet 1, `main.tex:228`): if some positive equality-free
sentence breaks `∧` on `B`, then `MC(B)` is `NP`-hard. -/
theorem npHard_MC_of_breaksAnd (hAnd : BreaksAnd L B) :
    NPHard (encPEFSentence v) (MC L B) := by
  obtain ⟨qsE, φ₁, φ₂, hE⟩ := hAnd
  refine CookLevin.SAT_npHard.trans ⟨reduceSATOfGadget qsE φ₁ φ₂ hE.1,
    computableInPolyTime_reduceSATOfGadget v qsE φ₁ φ₂ hE.1, fun M => ?_⟩
  exact ⟨reduceSATOfGadget_models_of_mem_SAT hE,
    fun h => by_contra fun hn => reduceSATOfGadget_notMem_of_notMem_SAT hE hn h⟩

/-- `lem:marcin-after-bodirsky-et-al` (bullet 2, `main.tex:229`): if some positive equality-free
sentence breaks `∨` on `B`, then `MC(B)` is `coNP`-hard. -/
theorem coNPHard_MC_of_breaksOr [L.IsRelational] (hOr : BreaksOr L B) :
    coNPHard (encPEFSentence v) (MC L B) := by
  have hAndDual : @BreaksAnd L B (@dualStructure L _ B inferInstance) :=
    (breaksAnd_dual_iff (B := B)).mpr hOr
  have hNP : NPHard (encPEFSentence v) (@MC L B (@dualStructure L _ B inferInstance)) :=
    @npHard_MC_of_breaksAnd L v B _ (@dualStructure L _ B inferInstance) hAndDual
  have hcoNP := (@npHard_MC_iff_coNPHard_dual L _ v B _ (@dualStructure L _ B inferInstance)).mp hNP
  rwa [dualStructure_dualStructure] at hcoNP

/-- `lem:marcin-after-bodirsky-et-al` (bullet 3, `main.tex:230`): if some positive equality-free
sentence breaks `∧` on `B` and some positive equality-free sentence breaks `∨` on `B`, then
`MC(B)` is `PSPACE`-hard. -/
theorem pspaceHard_MC_of_breaksAnd_breaksOr (hAnd : BreaksAnd L B) (hOr : BreaksOr L B) :
    PSPACEHard (encPEFSentence v) (MC L B) := by
  obtain ⟨qsE, φ₁, φ₂, hE⟩ := hAnd
  obtain ⟨qsU, ψ₁, ψ₂, hU⟩ := hOr
  refine TQBFCNF_pspaceHard.trans ⟨reduceTQBFOfGadgets qsE qsU φ₁ φ₂ ψ₁ ψ₂ hE.1 hU.1,
    computableInPolyTime_reduceTQBFOfGadgets v qsE qsU φ₁ φ₂ ψ₁ ψ₂ hE.1 hU.1, fun x => ?_⟩
  exact ⟨reduceTQBFOfGadgets_models_of_mem_TQBFCNF hE hU,
    fun h => by_contra fun hn => reduceTQBFOfGadgets_notMem_of_notMem_TQBFCNF hE hU hn h⟩

end MainHardness

end Papers.arxiv_2408_13840
