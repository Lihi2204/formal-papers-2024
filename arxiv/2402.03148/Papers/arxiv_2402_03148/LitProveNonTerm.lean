module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.LiteralErrata
import Papers.arxiv_2402_03148.ProofSearchTermination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Non-Termination of Literal `Prove_n^k`

Formalizes the faithful transition system `LitProveStep` for literal `alg:ProveDSk-logical`
(`proofsearch_new.tex:498-628`) of Lyon and van Berkel (`arXiv:2402.03148v2`) under standard
Lean axioms, and proves that on `◇[0]p ∨ ◇[1]q` (`n = 2, k = 0`), literal `Prove_2^0` admits an
infinite priority-respecting execution `litProve_exec` along which `Λ.labels.card`, `stitlc`
applications, and `IoaOp` applications all grow unboundedly, refuting literal
`lem:termination-label-intro` (claims 4–5) and `thm:termination-prove`.

## Main declarations
- `Papers.arxiv_2402_03148.LitSearchState`: Execution state of literal `Prove_n^k`.
- `Papers.arxiv_2402_03148.LitProveStep`: Priority-respecting one-step relation of literal
  `alg:ProveDSk-logical`.
- `Papers.arxiv_2402_03148.litProve_exec`, `litProve_exec_zero`, `litProve_exec_step`:
  Infinite execution of literal `Prove_2^0` on `loopFormula`.
- `Papers.arxiv_2402_03148.litProve_nonterminating`: Unbounded growth of labels, `stitlc`
  applications, and `IoaOp` applications along `litProve_exec`.

## Source correspondence
- `proofsearch_new.tex` (`alg:ProveDSk-logical`, `lem:termination-label-intro`,
  `thm:termination-prove`, lines 498–628 and 782–811).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Thread Extension for `IoaOp` -/

private def threadCast {n k : ℕ} {start Λ₁ Λ₂ : Sequent n} {ioa₁ ioa₂ : Finset ℕ}
    (hΛ : Λ₁ = Λ₂) (hioa : ioa₁ = ioa₂) (t : Thread n k start Λ₁ ioa₁) :
    Thread n k start Λ₂ ioa₂ := by subst hΛ; subst hioa; exact t

private theorem threadCast_genTree {n k w₀ : ℕ} {φ₀ : Formula n}
    {Λ₁ Λ₂ : Sequent n} {ioa₁ ioa₂ : Finset ℕ}
    (hΛ : Λ₁ = Λ₂) (hioa : ioa₁ = ioa₂)
    (t : Thread n k (Sequent.singleton n w₀ φ₀) Λ₁ ioa₁) :
    (threadCast hΛ hioa t).genTree = t.genTree := by subst hΛ; subst hioa; rfl

/-- Constructive thread extension matching `ioaOpFold` step-by-step via `ThreadStep.ioa`. -/
def appendIoaOpFoldThread {n k : ℕ} {start Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k start Λ ioa) (ws : List (Fin n → ℕ))
    (hws : ∀ w ∈ ws, IsIoaTuple Λ ioa w) :
    Thread n k start (ioaOpFold (Λ, ioa) ws).1 (ioaOpFold (Λ, ioa) ws).2 :=
  match ws with
  | [] =>
    threadCast (congrArg Prod.fst (ioaOpFold_nil (Λ, ioa)).symm)
      (congrArg Prod.snd (ioaOpFold_nil (Λ, ioa)).symm) t
  | w :: ws' =>
    have hw : IsIoaTuple Λ ioa w := hws w (by simp)
    have hstep : ThreadStep n k Λ ioa (.ioa w (ioaOpStepLabel (Λ, ioa)))
        ⟨Λ.rel ∪ ioaAtoms w (ioaOpStepLabel (Λ, ioa)), Λ.ideal, Λ.gamma⟩
        (insert (ioaOpStepLabel (Λ, ioa)) ioa) :=
      .ioa w (ioaOpStepLabel (Λ, ioa)) ((isIoaTuple_iff _ _ _).mp hw)
        (ioaOpStepLabel_not_mem_labels (Λ, ioa)) (ioaOpStepLabel_not_mem_ioa (Λ, ioa))
    let t1 : Thread n k start (ioaOpStep (Λ, ioa) w).1 (ioaOpStep (Λ, ioa) w).2 :=
      threadCast (congrArg Prod.fst (ioaOpStep_def (Λ, ioa) w).symm)
        (congrArg Prod.snd (ioaOpStep_def (Λ, ioa) w).symm)
        (t.snoc (.ioa w (ioaOpStepLabel (Λ, ioa))) hstep)
    have hws' :
        ∀ w' ∈ ws', IsIoaTuple (ioaOpStep (Λ, ioa) w).1 (ioaOpStep (Λ, ioa) w).2 w' := by
      intro w' hw'; rw [isIoaTuple_iff]; intro i
      have hwi := (isIoaTuple_iff _ _ _).mp (hws w' (by simp [hw'])) i
      refine ⟨Sequent.labels_mono (ioaOpStep_subset (Λ, ioa) w) hwi.1, ?_⟩
      rw [ioaOpStep_ioa, Finset.mem_insert, not_or]
      exact ⟨fun h' ↦ ioaOpStepLabel_not_mem_labels (Λ, ioa) (h' ▸ hwi.1), hwi.2⟩
    threadCast (congrArg Prod.fst (ioaOpFold_cons (Λ, ioa) w ws').symm)
      (congrArg Prod.snd (ioaOpFold_cons (Λ, ioa) w ws').symm)
      (appendIoaOpFoldThread t1 ws' hws')

private theorem appendIoaOpFoldThread_genTree {n k w₀ : ℕ} {φ₀ : Formula n}
    {Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ₀) Λ ioa)
    (ws : List (Fin n → ℕ)) (hws : ∀ w ∈ ws, IsIoaTuple Λ ioa w) :
    (appendIoaOpFoldThread t ws hws).genTree = t.genTree := by
  induction ws generalizing Λ ioa with
  | nil => simp only [appendIoaOpFoldThread]; exact threadCast_genTree _ _ _
  | cons w ws' ih =>
    simp only [appendIoaOpFoldThread]
    rw [threadCast_genTree, ih, threadCast_genTree, Thread.genTree_snoc_ioa]

/-- Extend a proof-search thread by one `IoaOp` macro-step (`alg:ProveDSk-logical`, line 624). -/
noncomputable def appendIoaOpThread {n k : ℕ} {start Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k start Λ ioa) :
    Thread n k start (ioaOp Λ ioa).1 (ioaOp Λ ioa).2 :=
  threadCast (congrArg Prod.fst (ioaOp_def Λ ioa).symm)
    (congrArg Prod.snd (ioaOp_def Λ ioa).symm)
    (appendIoaOpFoldThread t (unsatisfiedIoaTuples Λ ioa).toList
      (fun _ hw ↦ (mem_unsatisfiedIoaTuples_iff.mp (Finset.mem_toList.mp hw)).1))

theorem appendIoaOpThread_genTree {n k w₀ : ℕ} {φ₀ : Formula n}
    {Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ₀) Λ ioa) :
    (appendIoaOpThread t).genTree = t.genTree := by
  simp only [appendIoaOpThread]; rw [threadCast_genTree, appendIoaOpFoldThread_genTree]

/-! ### Literal `Prove_n^k` State and Priority Transition System -/

/-- Literal `(□_R)` guard negation (`alg:ProveDSk-logical`, line 588). -/
def LitBoxGuardSat {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ φ : Formula n, (w, .box φ) ∈ Λ.gamma → ∃ u ∈ Λ.labels, (u, φ) ∈ Λ.gamma

theorem litBoxGuardSat_iff {n : ℕ} (Λ : Sequent n) :
    LitBoxGuardSat Λ ↔
      ∀ w ∈ Λ.labels, ∀ φ : Formula n, (w, .box φ) ∈ Λ.gamma → ∃ u ∈ Λ.labels, (u, φ) ∈ Λ.gamma :=
  Iff.rfl

/-- Literal `(⊗_i R)` guard negation (`alg:ProveDSk-logical`, line 594). -/
def LitOiGuardSat {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
    (w, .ought i φ) ∈ Λ.gamma → ∃ u ∈ Λ.labels, (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma

theorem litOiGuardSat_iff {n : ℕ} (Λ : Sequent n) :
    LitOiGuardSat Λ ↔ ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
      (w, .ought i φ) ∈ Λ.gamma → ∃ u ∈ Λ.labels, (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma := Iff.rfl

/-- Literal `(D2_i)` guard negation (`alg:ProveDSk-logical`, line 601). -/
def LitD2GuardSat {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ i : Fin n, ∃ w ∈ Λ.labels, (i, w) ∈ Λ.ideal

theorem litD2GuardSat_iff {n : ℕ} (Λ : Sequent n) :
    LitD2GuardSat Λ ↔ ∀ i : Fin n, ∃ w ∈ Λ.labels, (i, w) ∈ Λ.ideal := Iff.rfl

/-- Relational-rule saturation prefix (`alg:ProveDSk-logical`, lines 508–535). -/
def LitRelSat {n : ℕ} (k : ℕ) (Λ : Sequent n) : Prop :=
  SatCRef Λ ∧ SatCEuc Λ ∧ SatCD3 Λ ∧ SatCAPC k Λ

theorem litRelSat_iff {n : ℕ} (k : ℕ) (Λ : Sequent n) :
    LitRelSat k Λ ↔ SatCRef Λ ∧ SatCEuc Λ ∧ SatCD3 Λ ∧ SatCAPC k Λ := Iff.rfl

/-- Non-generating saturation prefix (`alg:ProveDSk-logical`, lines 508–578). -/
def LitNonGenSat {n : ℕ} (k : ℕ) (Λ : Sequent n) : Prop :=
  LitRelSat k Λ ∧ SatCDis Λ ∧ SatCCon Λ ∧ SatCDia Λ ∧ SatCAgDia Λ ∧ SatCODi Λ

theorem litNonGenSat_iff {n : ℕ} (k : ℕ) (Λ : Sequent n) :
    LitNonGenSat k Λ ↔
      LitRelSat k Λ ∧ SatCDis Λ ∧ SatCCon Λ ∧ SatCDia Λ ∧ SatCAgDia Λ ∧ SatCODi Λ := Iff.rfl

/-- Pre-`[i]` saturation prefix (`alg:ProveDSk-logical`, lines 508–605). -/
def LitPreAgBoxSat {n : ℕ} (k : ℕ) (Λ : Sequent n) : Prop :=
  LitNonGenSat k Λ ∧ LitBoxGuardSat Λ ∧ LitOiGuardSat Λ ∧ LitD2GuardSat Λ

theorem litPreAgBoxSat_iff {n : ℕ} (k : ℕ) (Λ : Sequent n) :
    LitPreAgBoxSat k Λ ↔
      LitNonGenSat k Λ ∧ LitBoxGuardSat Λ ∧ LitOiGuardSat Λ ∧ LitD2GuardSat Λ := Iff.rfl

/-- Execution state of literal `Prove_n^k` (`alg:ProveDSk-logical`,
`proofsearch_new.tex:498-628`) starting from `∅ ⇒ w₀ : φ₀`. -/
structure LitSearchState (n k w₀ : ℕ) (φ₀ : Formula n) where
  /-- Current labeled sequent `Λ`. -/
  Λ : Sequent n
  /-- Finite set of `Ioa^T`-labels introduced so far. -/
  ioa : Finset ℕ
  /-- Proof-search thread witnessing reachability from `∅ ⇒ w₀ : φ₀`. -/
  thread : Thread n k (Sequent.singleton n w₀ φ₀) Λ ioa
  /-- Number of bottom-up `stitlc` applications along this execution. -/
  stitlcCount : ℕ
  /-- Number of bottom-up `IoaOp` applications along this execution. -/
  ioaOpCount : ℕ

/-- Initial execution state of literal `Prove_n^k` on `∅ ⇒ w₀ : φ₀`. -/
def LitSearchState.init (n k w₀ : ℕ) (φ₀ : Formula n) : LitSearchState n k w₀ φ₀ where
  Λ := Sequent.singleton n w₀ φ₀
  ioa := ∅
  thread := .nil
  stitlcCount := 0
  ioaOpCount := 0

@[simp] theorem LitSearchState.init_Λ (n k w₀ : ℕ) (φ₀ : Formula n) :
    (LitSearchState.init n k w₀ φ₀).Λ = Sequent.singleton n w₀ φ₀ := by rfl
@[simp] theorem LitSearchState.init_ioa (n k w₀ : ℕ) (φ₀ : Formula n) :
    (LitSearchState.init n k w₀ φ₀).ioa = ∅ := by rfl
@[simp] theorem LitSearchState.init_genTree (n k w₀ : ℕ) (φ₀ : Formula n) :
    (LitSearchState.init n k w₀ φ₀).thread.genTree = GenTree.singleton w₀ := Thread.genTree_nil
@[simp] theorem LitSearchState.init_stitlcCount (n k w₀ : ℕ) (φ₀ : Formula n) :
    (LitSearchState.init n k w₀ φ₀).stitlcCount = 0 := by rfl
@[simp] theorem LitSearchState.init_ioaOpCount (n k w₀ : ℕ) (φ₀ : Formula n) :
    (LitSearchState.init n k w₀ φ₀).ioaOpCount = 0 := by rfl

/-- Faithful priority-respecting one-step transition relation of literal `Prove_n^k`
(`alg:ProveDSk-logical`, `proofsearch_new.tex:502-628`). Each constructor enforces the
non-halting guards (`SatCId` and `¬ IsStable`), the exact top-to-bottom priority saturation
conditions of all earlier branches, and the rule's own applicability condition. -/
inductive LitProveStep {n k w₀ : ℕ} {φ₀ : Formula n} :
    LitSearchState n k w₀ φ₀ → LitSearchState n k w₀ φ₀ → Prop
  | ref {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (i : Fin n) (w : ℕ) (hw : w ∈ s.Λ.labels) (hnew : (i, w, w) ∉ s.Λ.rel) :
      LitProveStep s ⟨⟨insert (i, w, w) s.Λ.rel, s.Λ.ideal, s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.ref i w hw)), s.stitlcCount, s.ioaOpCount⟩
  | euc {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (href : SatCRef s.Λ) (i : Fin n) (w u v : ℕ)
      (hwu : (i, w, u) ∈ s.Λ.rel) (hwv : (i, w, v) ∈ s.Λ.rel) (hnew : (i, u, v) ∉ s.Λ.rel) :
      LitProveStep s ⟨⟨insert (i, u, v) s.Λ.rel, s.Λ.ideal, s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.euc i w u v hwu hwv)), s.stitlcCount, s.ioaOpCount⟩
  | d3 {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (href : SatCRef s.Λ) (heuc : SatCEuc s.Λ) (i : Fin n) (w u : ℕ)
      (hrel : (i, w, u) ∈ s.Λ.rel) (hideal : (i, w) ∈ s.Λ.ideal) (hnew : (i, u) ∉ s.Λ.ideal) :
      LitProveStep s ⟨⟨s.Λ.rel, insert (i, u) s.Λ.ideal, s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.d3 i w u hrel hideal)), s.stitlcCount, s.ioaOpCount⟩
  | apc {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (href : SatCRef s.Λ) (heuc : SatCEuc s.Λ) (hd3 : SatCD3 s.Λ)
      (hk : 0 < k) (i : Fin n) (w : Fin (k + 1) → ℕ) (hw : ∀ r, w r ∈ s.Λ.labels)
      (hnew : ∀ a b : Fin (k + 1), a ≠ b → (i, w a, w b) ∉ s.Λ.rel)
      (m j : Fin (k + 1)) (hmj : m < j) :
      LitProveStep s ⟨⟨insert (i, w m, w j) s.Λ.rel, s.Λ.ideal, s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.apc hk i w hw m j hmj)), s.stitlcCount, s.ioaOpCount⟩
  | disR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hrel : LitRelSat k s.Λ) (w : ℕ) (φ ψ : Formula n) (hmem : (w, .or φ ψ) ∈ s.Λ.gamma)
      (hnew : (w, φ) ∉ s.Λ.gamma ∨ (w, ψ) ∉ s.Λ.gamma) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (w, φ) (insert (w, ψ) s.Λ.gamma)⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.disR w φ ψ hmem)), s.stitlcCount, s.ioaOpCount⟩
  | conRL {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hrel : LitRelSat k s.Λ) (hdis : SatCDis s.Λ) (w : ℕ) (φ ψ : Formula n)
      (hmem : (w, .and φ ψ) ∈ s.Λ.gamma) (hnew : (w, φ) ∉ s.Λ.gamma ∧ (w, ψ) ∉ s.Λ.gamma) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (w, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.conRL w φ ψ hmem)), s.stitlcCount, s.ioaOpCount⟩
  | conRR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hrel : LitRelSat k s.Λ) (hdis : SatCDis s.Λ) (w : ℕ) (φ ψ : Formula n)
      (hmem : (w, .and φ ψ) ∈ s.Λ.gamma) (hnew : (w, φ) ∉ s.Λ.gamma ∧ (w, ψ) ∉ s.Λ.gamma) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (w, ψ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.conRR w φ ψ hmem)), s.stitlcCount, s.ioaOpCount⟩
  | diaR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hrel : LitRelSat k s.Λ) (hdis : SatCDis s.Λ) (hcon : SatCCon s.Λ)
      (w u : ℕ) (φ : Formula n) (hmem : (w, .dia φ) ∈ s.Λ.gamma) (hu : u ∈ s.Λ.labels)
      (hnew : (u, φ) ∉ s.Λ.gamma) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (u, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.diaR w u φ hmem hu)), s.stitlcCount, s.ioaOpCount⟩
  | agDiaLC {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hrel : LitRelSat k s.Λ) (hdis : SatCDis s.Λ) (hcon : SatCCon s.Λ) (hdia : SatCDia s.Λ)
      (i : Fin n) (w u : ℕ) (φ : Formula n) (hr : (i, w, u) ∈ s.Λ.rel)
      (hmem : (w, .agDia i φ) ∈ s.Λ.gamma)
      (hnew : (u, φ) ∉ s.Λ.gamma ∨ (u, .agDia i φ) ∉ s.Λ.gamma) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (u, φ) (insert (u, .agDia i φ) s.Λ.gamma)⟩,
        s.ioa, s.thread.snoc .nonGen (.nonGen (.agDiaLC i w u φ hr hmem)),
        s.stitlcCount, s.ioaOpCount⟩
  | permR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hrel : LitRelSat k s.Λ) (hdis : SatCDis s.Λ) (hcon : SatCCon s.Λ) (hdia : SatCDia s.Λ)
      (hagDia : SatCAgDia s.Λ) (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hideal : (i, u) ∈ s.Λ.ideal) (hmem : (w, .perm i φ) ∈ s.Λ.gamma)
      (hnew : (u, φ) ∉ s.Λ.gamma) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (u, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc .nonGen (.nonGen (.permR i w u φ hideal hmem)), s.stitlcCount, s.ioaOpCount⟩
  | boxR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hng : LitNonGenSat k s.Λ) (w v : ℕ) (φ : Formula n) (hmem : (w, .box φ) ∈ s.Λ.gamma)
      (hno : ∀ u ∈ s.Λ.labels, (u, φ) ∉ s.Λ.gamma) (hv : v ∉ s.Λ.labels) (hv_ioa : v ∉ s.ioa) :
      LitProveStep s ⟨⟨s.Λ.rel, s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc (.boxR w v φ) (.boxR w v φ hmem hv hv_ioa), s.stitlcCount, s.ioaOpCount⟩
  | oughtR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hng : LitNonGenSat k s.Λ) (hbox : LitBoxGuardSat s.Λ) (i : Fin n) (w v : ℕ) (φ : Formula n)
      (hmem : (w, .ought i φ) ∈ s.Λ.gamma)
      (hno : ∀ u ∈ s.Λ.labels, (i, u) ∈ s.Λ.ideal → (u, φ) ∉ s.Λ.gamma)
      (hv : v ∉ s.Λ.labels) (hv_ioa : v ∉ s.ioa) :
      LitProveStep s ⟨⟨s.Λ.rel, insert (i, v) s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc (.oughtR i w v φ) (.oughtR i w v φ hmem hv hv_ioa),
        s.stitlcCount, s.ioaOpCount⟩
  | d2 {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hng : LitNonGenSat k s.Λ) (hbox : LitBoxGuardSat s.Λ) (hoi : LitOiGuardSat s.Λ)
      (i : Fin n) (u : ℕ) (hno : ∀ w ∈ s.Λ.labels, (i, w) ∉ s.Λ.ideal)
      (hu : u ∉ s.Λ.labels) (hu_ioa : u ∉ s.ioa) :
      LitProveStep s ⟨⟨s.Λ.rel, insert (i, u) s.Λ.ideal, s.Λ.gamma⟩, s.ioa,
        s.thread.snoc (.d2 i u) (.d2 i u hu hu_ioa), s.stitlcCount, s.ioaOpCount⟩
  | agBoxR {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hpre : LitPreAgBoxSat k s.Λ) (i : Fin n) (w v : ℕ) (φ : Formula n)
      (hmem : (w, .agBox i φ) ∈ s.Λ.gamma) (hunb : Unblocked s.Λ s.thread.genTree w)
      (hno : ∀ u ∈ s.Λ.labels, (i, w, u) ∈ s.Λ.rel → (u, φ) ∉ s.Λ.gamma)
      (hw_nioa : w ∉ s.ioa) (hv : v ∉ s.Λ.labels) (hv_ioa : v ∉ s.ioa) :
      LitProveStep s ⟨⟨insert (i, w, v) s.Λ.rel, s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc (.agBoxR i w v φ) (.agBoxR i w v φ hmem hw_nioa hv hv_ioa),
        s.stitlcCount, s.ioaOpCount⟩
  | stitlc {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hpre : LitPreAgBoxSat k s.Λ) (i : Fin n) (v w z : ℕ) (φ : Formula n)
      (hmem : (w, .agBox i φ) ∈ s.Λ.gamma) (hunb : Unblocked s.Λ s.thread.genTree w)
      (hno : ∀ u ∈ s.Λ.labels, (i, w, u) ∈ s.Λ.rel → (u, φ) ∉ s.Λ.gamma)
      (hw_ioa : w ∈ s.ioa) (hv_nioa : v ∉ s.ioa) (hrel : (i, v, w) ∈ s.Λ.rel)
      (hz : z ∉ s.Λ.labels) (hz_ioa : z ∉ s.ioa) :
      LitProveStep s ⟨⟨insert (i, v, z) s.Λ.rel, s.Λ.ideal, insert (z, φ) s.Λ.gamma⟩, s.ioa,
        s.thread.snoc (.stitlc i v w z φ) (.stitlc i v w z φ hrel hmem hv_nioa hz hz_ioa),
        s.stitlcCount + 1, s.ioaOpCount⟩
  | ioaOp {s} (hid : SatCId s.Λ) (hns : ¬ IsStable k s.Λ s.thread.genTree s.ioa)
      (hpre : LitPreAgBoxSat k s.Λ) (hagBox : SatCAgBox s.Λ s.thread.genTree)
      (hunsat : ∃ w : Fin n → ℕ, IsIoaTuple s.Λ s.ioa w ∧ ¬ IoaTupleSatisfied s.Λ s.ioa w) :
      LitProveStep s ⟨(ioaOp s.Λ s.ioa).1, (ioaOp s.Λ s.ioa).2,
        appendIoaOpThread s.thread, s.stitlcCount, s.ioaOpCount + 1⟩

/-! ### Invariant and Non-Stability for `◇[0]p ∨ ◇[1]q` (`n = 2, k = 0`) -/

private abbrev lBox0 : Formula 2 := .agBox 0 (.var 0)
private abbrev lBox1 : Formula 2 := .agBox 1 (.var 1)
private abbrev lDia0 : Formula 2 := .dia lBox0
private abbrev lDia1 : Formula 2 := .dia lBox1

private theorem lab_of_rel_l {n : ℕ} {Λ : Sequent n} {i : Fin n} {a b : ℕ}
    (h : (i, a, b) ∈ Λ.rel) : a ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inl ⟨i, b, h⟩)
private theorem lab_of_rel_r {n : ℕ} {Λ : Sequent n} {i : Fin n} {a b : ℕ}
    (h : (i, a, b) ∈ Λ.rel) : b ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, a, h⟩))
private theorem lab_of_ideal {n : ℕ} {Λ : Sequent n} {i : Fin n} {a : ℕ}
    (h : (i, a) ∈ Λ.ideal) : a ∈ Λ.labels :=
  Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, h⟩)))
private theorem lab_of_gamma {n : ℕ} {Λ : Sequent n} {a : ℕ} {φ : Formula n}
    (h : (a, φ) ∈ Λ.gamma) : a ∈ Λ.labels :=
  Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩)))

private theorem mem_loopSubformulas_iff {φ : Formula 2} :
    φ ∈ loopFormula.subformulas ↔
      φ = loopFormula ∨ φ = lDia0 ∨ φ = lDia1 ∨ φ = lBox0 ∨ φ = lBox1 ∨
        φ = .var 0 ∨ φ = .var 1 := by
  rw [loopFormula_def]
  simp only [Formula.subformulas_or, Formula.subformulas_dia, Formula.subformulas_agBox,
    Formula.subformulas_var, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

private theorem loopSub_no_neg {φ : Formula 2}
    (h : φ ∈ loopFormula.subformulas) : φ.neg ∉ loopFormula.subformulas := by
  rw [mem_loopSubformulas_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopFormula_def]

private theorem agBox_mem_loopSub_eq {i : Fin 2} {φ : Formula 2}
    (h : Formula.agBox i φ ∈ loopFormula.subformulas) : φ = .var i.1 := by
  rw [mem_loopSubformulas_iff] at h
  rcases h with h | h | h | h | h | h | h
  · rw [loopFormula_def] at h; cases h
  · cases h
  · cases h
  · cases h; rfl
  · cases h; rfl
  all_goals cases h

private theorem dia_mem_loopSub_mem {φ : Formula 2}
    (h : Formula.dia φ ∈ loopFormula.subformulas) :
    φ ∈ loopFormula.subformulas ∧ ∀ j : Fin 2, φ ≠ .var j.1 := by
  rw [mem_loopSubformulas_iff] at h
  rcases h with h | h | h | h | h | h | h
  · rw [loopFormula_def] at h; cases h
  · cases h; exact ⟨mem_loopSubformulas_iff.mpr (by simp), fun _ ↦ by simp⟩
  · cases h; exact ⟨mem_loopSubformulas_iff.mpr (by simp), fun _ ↦ by simp⟩
  all_goals cases h

private theorem or_mem_loopSub_mem {φ ψ : Formula 2}
    (h : Formula.or φ ψ ∈ loopFormula.subformulas) :
    φ ∈ loopFormula.subformulas ∧ ψ ∈ loopFormula.subformulas ∧
      (∀ j : Fin 2, φ ≠ .var j.1) ∧ (∀ j : Fin 2, ψ ≠ .var j.1) := by
  rw [mem_loopSubformulas_iff] at h
  rcases h with h | h | h | h | h | h | h
  · rw [loopFormula_def] at h; cases h
    exact ⟨mem_loopSubformulas_iff.mpr (by simp), mem_loopSubformulas_iff.mpr (by simp),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  all_goals cases h

private theorem not_mem_loopSub_unused {φ : Formula 2}
    (h : (∃ a b, φ = .and a b) ∨ (∃ i a, φ = .agDia i a) ∨ (∃ i a, φ = .perm i a) ∨
      (∃ a, φ = .box a) ∨ (∃ i a, φ = .ought i a)) : φ ∉ loopFormula.subformulas := by
  intro hm; rw [mem_loopSubformulas_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
    simp [loopFormula_def] at h

private theorem root_mem_vertices_zero {s : LitSearchState 2 0 0 loopFormula} :
    0 ∈ s.thread.genTree.vertices :=
  Eq.mp (congrArg (· ∈ s.thread.genTree.vertices) s.thread.genTree_root) s.thread.genTree.root_mem

private theorem depth_zero_eq_zero {s : LitSearchState 2 0 0 loopFormula} :
    s.thread.genTree.depth 0 = 0 :=
  (congrArg s.thread.genTree.depth s.thread.genTree_root.symm).trans (GenTree.depth_root _)

private structure RepInv (Λ : Sequent 2) (T : GenTree) (rep : Fin 2 → ℕ → ℕ) : Prop where
  mem : ∀ i x, x ∈ Λ.labels → rep i x ∈ T.vertices
  rel : ∀ i a b, (i, a, b) ∈ Λ.rel → rep i a = rep i b
  depth_le : ∀ i x, x ∈ T.vertices → T.depth (rep i x) ≤ T.depth x
  self : ∀ x ∈ T.vertices, ∃ i : Fin 2, rep i x = x
  var_lt : ∀ (i : Fin 2) (x : ℕ), (x, .var i.1) ∈ Λ.gamma →
    x ∈ T.vertices ∧ T.depth (rep i x) < T.depth x

private structure LoopInv (s : LitSearchState 2 0 0 loopFormula) : Prop where
  sub_closed : ∀ {w φ}, (w, φ) ∈ s.Λ.gamma → φ ∈ loopFormula.subformulas
  ideal_root_child : ∀ i : Fin 2, (∃ w ∈ s.Λ.labels, (i, w) ∈ s.Λ.ideal) →
    ∃ r ∈ s.Λ.labels, s.thread.genTree.parent r = some 0 ∧ (i, r) ∈ s.Λ.ideal
  has_rep : ∃ rep : Fin 2 → ℕ → ℕ, RepInv s.Λ s.thread.genTree rep

private theorem loopInv_init : LoopInv (LitSearchState.init 2 0 0 loopFormula) := by
  refine ⟨?_, fun _ ⟨_, _, hw⟩ ↦ by simp [LitSearchState.init_Λ] at hw,
    ⟨fun _ _ ↦ 0, fun _ _ _ ↦ by simp [LitSearchState.init_genTree],
      fun _ _ _ h ↦ by simp [LitSearchState.init_Λ] at h, ?_, ?_, ?_⟩⟩
  · intro w φ h; simp only [LitSearchState.init_Λ, Sequent.singleton_gamma, Finset.mem_singleton,
      Prod.mk.injEq] at h; rw [h.2]; exact Formula.mem_subformulas_self _
  · intro _ _ _; rw [LitSearchState.init_genTree]
    have h0 : (GenTree.singleton 0).depth 0 = 0 := by
      simpa using GenTree.depth_root (GenTree.singleton 0)
    omega
  · intro x hx; rw [LitSearchState.init_genTree, GenTree.singleton_vertices] at hx
    exact ⟨0, (Finset.mem_singleton.mp hx).symm⟩
  · intro _ _ h; simp only [LitSearchState.init_Λ, Sequent.singleton_gamma, Finset.mem_singleton,
      Prod.mk.injEq] at h; have hv := h.2; rw [loopFormula_def] at hv; cases hv

private theorem repInv_riPath {Λ : Sequent 2} {T : GenTree} {rep : Fin 2 → ℕ → ℕ}
    (hrep : RepInv Λ T rep) {i : Fin 2} {a b : ℕ} (h : RiPath Λ.rel i a b) :
    rep i a = rep i b := by
  induction h using riPath_ind with
  | refl => rfl
  | tail _ hstep ih =>
    exact hstep.elim (fun h1 ↦ ih.trans (hrep.rel i _ _ h1))
      (fun h2 ↦ ih.trans (hrep.rel i _ _ h2).symm)

private theorem loopInv_satCId {s : LitSearchState 2 0 0 loopFormula} (h : LoopInv s) :
    SatCId s.Λ :=
  (satCId_iff _).mpr fun _ _ _ hφ hneg ↦ loopSub_no_neg (h.sub_closed hφ) (h.sub_closed hneg)

private theorem loopInv_not_isStable {s : LitSearchState 2 0 0 loopFormula} (h : LoopInv s) :
    ¬ IsStable 0 s.Λ s.thread.genTree s.ioa := by
  intro hstab
  rcases h.has_rep with ⟨rep, hrep⟩
  let T := s.thread.genTree
  have hinv := s.thread.genTree_invariants
  rcases Finset.exists_max_image T.vertices T.depth ⟨T.root, T.root_mem⟩ with ⟨w, hw_v, hw_max⟩
  rcases hrep.self w hw_v with ⟨i, hi⟩
  have hw_lab : w ∈ s.Λ.labels := hinv.2.1 hw_v
  rcases (ioaTupleSatisfied_iff _ _ _).mp
      ((ioaSequentSatisfied_iff _ _).mp hstab.ioa (fun _ : Fin 2 ↦ w) (fun _ ↦ hw_lab)) with
    ⟨u, hu_lab, hu_ioa, hu_path⟩
  have hrep_u : rep i u = w := (repInv_riPath hrep (hu_path i)).symm.trans hi
  have h0_loop : (0, loopFormula) ∈ s.Λ.gamma := Sequent.subset_gamma s.thread.subset (by simp)
  have hdis := (satCDis_iff _).mp hstab.dis 0 (lab_of_gamma h0_loop) lDia0 lDia1
    (by rw [← loopFormula_def]; exact h0_loop)
  have hu_box : (u, .agBox i (.var i.1)) ∈ s.Λ.gamma := by
    match i with
    | ⟨0, _⟩ => exact (satCDia_iff _).mp hstab.dia 0 (lab_of_gamma h0_loop) u hu_lab lBox0 hdis.1
    | ⟨1, _⟩ => exact (satCDia_iff _).mp hstab.dia 0 (lab_of_gamma h0_loop) u hu_lab lBox1 hdis.2
  rcases (satCAgBox_iff _ _).mp hstab.agBox u hu_lab i (.var i.1) hu_box
      (s.thread.ioa_unblocked hu_ioa) with ⟨x, _, hux, hx_var⟩
  have hrep_x : rep i x = w := (hrep.rel i u x hux).symm.trans hrep_u
  rcases hrep.var_lt i x hx_var with ⟨hx_v, hx_lt⟩
  rw [hrep_x] at hx_lt
  exact absurd (hw_max x hx_v) (Nat.not_le.mpr hx_lt)

private theorem repInv_ioaOpStep {state : Sequent 2 × Finset ℕ} {T : GenTree}
    {rep : Fin 2 → ℕ → ℕ} {w : Fin 2 → ℕ}
    (hsub : T.vertices ⊆ state.1.labels) (hw : ∀ i : Fin 2, w i ∈ state.1.labels)
    (hrep : RepInv state.1 T rep) :
    ∃ rep' : Fin 2 → ℕ → ℕ, RepInv (ioaOpStep state w).1 T rep' := by
  let u := ioaOpStepLabel state
  have hu : u ∉ state.1.labels := ioaOpStepLabel_not_mem_labels state
  refine ⟨fun j x ↦ if x = u then rep j (w j) else rep j x, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x hx; rw [ioaOpStep_def] at hx
    by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte]; exact hrep.mem j (w j) (hw j)
    · simp only [hxu, ↓reduceIte]
      rcases mem_labels_union_ioa hx with h' | ⟨r, rfl⟩ | h'
      · exact hrep.mem j x h'
      · exact hrep.mem j (w r) (hw r)
      · exact absurd h' hxu
  · intro j a b hab; rw [ioaOpStep_rel, Finset.mem_union] at hab
    rcases hab with hab | hab
    · have ha : a ≠ u := fun h' ↦ hu (h' ▸ lab_of_rel_l hab)
      have hb : b ≠ u := fun h' ↦ hu (h' ▸ lab_of_rel_r hab)
      simp only [ha, hb, ↓reduceIte]; exact hrep.rel j a b hab
    · rcases mem_ioaAtoms_iff.mp hab with ⟨ha, hb⟩
      dsimp only at ha hb; subst ha; subst hb
      have hne : w j ≠ u := fun h' ↦ hu (h' ▸ hw j)
      simp [hne, u]
  · intro j x hx
    have hxu : x ≠ u := fun h' ↦ hu (h' ▸ hsub hx)
    simp only [hxu, ↓reduceIte]; exact hrep.depth_le j x hx
  · intro x hx
    have hxu : x ≠ u := fun h' ↦ hu (h' ▸ hsub hx)
    rcases hrep.self x hx with ⟨j, hj⟩; exact ⟨j, by simp [hxu, hj]⟩
  · intro j x hx; rw [ioaOpStep_gamma] at hx
    rcases hrep.var_lt j x hx with ⟨hx_v, hx_lt⟩
    have hxu : x ≠ u := fun h' ↦ hu (h' ▸ hsub hx_v)
    simp only [hxu, ↓reduceIte]; exact ⟨hx_v, hx_lt⟩

private theorem repInv_ioaOpFold {state : Sequent 2 × Finset ℕ} {T : GenTree}
    {ws : List (Fin 2 → ℕ)} (hsub : T.vertices ⊆ state.1.labels)
    (hws : ∀ w ∈ ws, ∀ i : Fin 2, w i ∈ state.1.labels)
    (hrep : ∃ rep, RepInv state.1 T rep) :
    ∃ rep', RepInv (ioaOpFold state ws).1 T rep' := by
  induction ws generalizing state with
  | nil => rw [ioaOpFold_nil]; exact hrep
  | cons w ws' ih =>
    rw [ioaOpFold_cons]; rcases hrep with ⟨rep, hrep⟩
    exact ih (hsub.trans (Sequent.labels_mono (ioaOpStep_subset state w)))
      (fun w' hw' i ↦ Sequent.labels_mono (ioaOpStep_subset state w) (hws w' (by simp [hw']) i))
      (repInv_ioaOpStep hsub (hws w (by simp)) hrep)

private theorem repInv_addChild_agBox {Λ : Sequent 2} {T : GenTree} {rep : Fin 2 → ℕ → ℕ}
    {i : Fin 2} {p v : ℕ} (hT : T.IsTree) (hsub : T.vertices ⊆ Λ.labels)
    (hp_v : p ∈ T.vertices) (hv : v ∉ Λ.labels) (hrep : RepInv Λ T rep) :
    ∃ rep' : Fin 2 → ℕ → ℕ,
      RepInv ⟨insert (i, p, v) Λ.rel, Λ.ideal, insert (v, .var i.1) Λ.gamma⟩
        (T.addEdge p v) rep' := by
  have hv_T : v ∉ T.vertices := fun h ↦ hv (hsub h)
  have hp_lab : p ∈ Λ.labels := hsub hp_v
  have hpv : p ≠ v := fun h ↦ hv (h ▸ hp_lab)
  let rep' : Fin 2 → ℕ → ℕ := fun j x ↦ if x = v then (if j = i then rep i p else v) else rep j x
  refine ⟨rep', ?_, ?_, ?_, ?_, ?_⟩
  · intro j x hx; rw [GenTree.addEdge_vertices hp_v hv_T]
    by_cases hxv : x = v
    · subst hxv; simp only [rep', ↓reduceIte]; split_ifs
      · exact Finset.mem_insert_of_mem (hrep.mem i p hp_lab)
      · exact Finset.mem_insert_self _ _
    · simp only [rep', hxv, ↓reduceIte]; rw [mem_labels_insert_gamma, mem_labels_insert_rel] at hx
      rcases hx with h' | h' | h' | hx'
      · exact absurd h' hxv
      · exact Finset.mem_insert_of_mem (hrep.mem j x (h' ▸ hp_lab))
      · exact absurd h' hxv
      · exact Finset.mem_insert_of_mem (hrep.mem j x hx')
  · intro j a b hab; rw [Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl, rfl⟩ | hab
    · simp [rep', hpv]
    · have ha : a ≠ v := fun h' ↦ hv (h' ▸ lab_of_rel_l hab)
      have hb : b ≠ v := fun h' ↦ hv (h' ▸ lab_of_rel_r hab)
      simp only [rep', ha, hb, ↓reduceIte]; exact hrep.rel j a b hab
  · intro j x hx; rw [GenTree.addEdge_vertices hp_v hv_T, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · rw [GenTree.depth_addEdge_self hT hp_v hv_T]; simp only [rep', ↓reduceIte]; split_ifs
      · rw [GenTree.depth_addEdge_of_mem hT hp_v hv_T (hrep.mem i p hp_lab)]
        exact Nat.le_succ_of_le (hrep.depth_le i p hp_v)
      · rw [GenTree.depth_addEdge_self hT hp_v hv_T]
    · have hxv : x ≠ v := fun h' ↦ hv_T (h' ▸ hx); simp only [rep', hxv, ↓reduceIte]
      rw [GenTree.depth_addEdge_of_mem hT hp_v hv_T (hrep.mem j x (hsub hx)),
          GenTree.depth_addEdge_of_mem hT hp_v hv_T hx]; exact hrep.depth_le j x hx
  · intro x hx; rw [GenTree.addEdge_vertices hp_v hv_T, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · let j : Fin 2 := ⟨1 - i.1, by omega⟩
      have hji : j ≠ i := fun heq ↦ by have := congrArg Fin.val heq; dsimp [j] at this; omega
      exact ⟨j, by simp [rep', hji]⟩
    · have hxv : x ≠ v := fun h' ↦ hv_T (h' ▸ hx)
      rcases hrep.self x hx with ⟨j, hj⟩; exact ⟨j, by simp [rep', hxv, hj]⟩
  · intro j x hx; rw [Finset.mem_insert, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, hvar⟩ | hx
    · have hji : j = i := Fin.ext (Formula.var.inj hvar); subst hji
      refine ⟨by rw [GenTree.addEdge_vertices hp_v hv_T]; exact Finset.mem_insert_self _ _, ?_⟩
      simp only [rep', ↓reduceIte]
      rw [GenTree.depth_addEdge_of_mem hT hp_v hv_T (hrep.mem j p hp_lab),
          GenTree.depth_addEdge_self hT hp_v hv_T]; exact Nat.lt_succ_of_le (hrep.depth_le j p hp_v)
    · rcases hrep.var_lt j x hx with ⟨hx_v, hx_lt⟩
      have hxv : x ≠ v := fun h' ↦ hv_T (h' ▸ hx_v)
      refine ⟨by rw [GenTree.addEdge_vertices hp_v hv_T]; exact Finset.mem_insert_of_mem hx_v, ?_⟩
      simp only [rep', hxv, ↓reduceIte]
      rw [GenTree.depth_addEdge_of_mem hT hp_v hv_T (hrep.mem j x (hsub hx_v)),
          GenTree.depth_addEdge_of_mem hT hp_v hv_T hx_v]; exact hx_lt

private theorem loopInv_sameTree {s s' : LitSearchState 2 0 0 loopFormula}
    (hinv : LoopInv s) (hTeq : s'.thread.genTree = s.thread.genTree)
    (hlab : s'.Λ.labels = s.Λ.labels)
    (hsub_cl : ∀ {w φ}, (w, φ) ∈ s'.Λ.gamma → φ ∈ loopFormula.subformulas)
    (hideal : ∀ i : Fin 2, (∃ w ∈ s'.Λ.labels, (i, w) ∈ s'.Λ.ideal) →
      ∃ r ∈ s'.Λ.labels, s.thread.genTree.parent r = some 0 ∧ (i, r) ∈ s'.Λ.ideal)
    (hrel_pres : ∀ rep, RepInv s.Λ s.thread.genTree rep →
      ∀ i a b, (i, a, b) ∈ s'.Λ.rel → rep i a = rep i b)
    (hvar_pres : ∀ (i : Fin 2) (x : ℕ), (x, .var i.1) ∈ s'.Λ.gamma →
      (x, .var i.1) ∈ s.Λ.gamma) : LoopInv s' := by
  rcases hinv.has_rep with ⟨rep, hrep⟩
  refine ⟨hsub_cl, fun i hi ↦ by rw [hTeq]; exact hideal i hi, ⟨rep, ?_⟩⟩
  rw [hTeq]
  exact ⟨fun i x hx ↦ hrep.mem i x (hlab ▸ hx), hrel_pres rep hrep, hrep.depth_le, hrep.self,
    fun i x hx ↦ hrep.var_lt i x (hvar_pres i x hx)⟩

private theorem loopInv_addChild_agBox {s s' : LitSearchState 2 0 0 loopFormula}
    {i : Fin 2} {p v : ℕ} (hinv : LoopInv s)
    (hΛ : s'.Λ = ⟨insert (i, p, v) s.Λ.rel, s.Λ.ideal, insert (v, .var i.1) s.Λ.gamma⟩)
    (hT_eq : s'.thread.genTree = s.thread.genTree.addEdge p v)
    (hp_T : p ∈ s.thread.genTree.vertices) (hv : v ∉ s.Λ.labels) : LoopInv s' := by
  have hti := s.thread.genTree_invariants
  have hv_T : v ∉ s.thread.genTree.vertices := fun h ↦ hv (hti.2.1 h)
  rcases hinv.has_rep with ⟨rep, hrep⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x χ hχ; rw [hΛ, Finset.mem_insert, Prod.mk.injEq] at hχ
    rcases hχ with ⟨_, rfl⟩ | hχ
    · rw [mem_loopSubformulas_iff]; match i with | ⟨0, _⟩ | ⟨1, _⟩ => simp
    · exact hinv.sub_closed hχ
  · intro j ⟨x, _, hx_id⟩; rw [hΛ] at hx_id
    rcases hinv.ideal_root_child j ⟨x, lab_of_ideal hx_id, hx_id⟩ with ⟨r, hr_lab, hr_par, hr_id⟩
    have hrv : r ≠ v := fun h' ↦ hv (h' ▸ hr_lab)
    refine ⟨r, ?_, by rw [hT_eq, GenTree.addEdge_parent_ne hp_T hv_T hrv]; exact hr_par,
      by rw [hΛ]; exact hr_id⟩
    rw [hΛ, mem_labels_insert_gamma, mem_labels_insert_rel]; exact Or.inr (Or.inr (Or.inr hr_lab))
  · rw [hT_eq, hΛ]; exact repInv_addChild_agBox hti.1 hti.2.1 hp_T hv hrep

private theorem loopInv_step {s s' : LitSearchState 2 0 0 loopFormula}
    (hinv : LoopInv s) (hstep : LitProveStep s s') : LoopInv s' := by
  have hti := s.thread.genTree_invariants
  have hT := hti.1; have hsubT := hti.2.1; have hcovT := hti.2.2.1
  have h0_T : 0 ∈ s.thread.genTree.vertices := root_mem_vertices_zero
  cases hstep with
  | ref _ _ i w hw _ =>
    have hlab := (NonGenStep.ref (k := 0) i w hw).labels_eq
    refine loopInv_sameTree hinv (Thread.genTree_snoc_nonGen _ _) hlab hinv.sub_closed
      (fun j hj ↦ by rw [hlab] at hj ⊢; exact hinv.ideal_root_child j hj) ?_ (fun _ _ h ↦ h)
    intro rep hrep j a b hab; rw [Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq] at hab
    exact hab.elim (fun ⟨_, ha, hb⟩ ↦ by subst ha; subst hb; rfl) (hrep.rel j a b)
  | euc _ _ _ i w u v hwu hwv _ =>
    have hlab := (NonGenStep.euc (k := 0) i w u v hwu hwv).labels_eq
    refine loopInv_sameTree hinv (Thread.genTree_snoc_nonGen _ _) hlab hinv.sub_closed
      (fun j hj ↦ by rw [hlab] at hj ⊢; exact hinv.ideal_root_child j hj) ?_ (fun _ _ h ↦ h)
    intro rep hrep j a b hab; rw [Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq] at hab
    exact hab.elim (fun ⟨hj, ha, hb⟩ ↦ by
      subst hj; subst ha; subst hb; exact (hrep.rel j w a hwu).symm.trans (hrep.rel j w b hwv))
      (hrep.rel j a b)
  | d3 _ _ _ _ i w u hrel hideal _ =>
    have hlab := (NonGenStep.d3 (k := 0) i w u hrel hideal).labels_eq
    refine loopInv_sameTree hinv (Thread.genTree_snoc_nonGen _ _) hlab hinv.sub_closed ?_
      (fun _ hrep ↦ hrep.rel) (fun _ _ h ↦ h)
    intro j ⟨x, hx_lab, hx_id⟩; rw [Finset.mem_insert, Prod.mk.injEq] at hx_id
    rcases hinv.ideal_root_child j (hx_id.elim
        (fun ⟨hj, _⟩ ↦ by subst hj; exact ⟨w, lab_of_rel_l hrel, hideal⟩)
        (fun h' ↦ ⟨x, hlab ▸ hx_lab, h'⟩)) with ⟨r, hr_lab, hr_par, hr_id⟩
    exact ⟨r, hlab.symm ▸ hr_lab, hr_par, Finset.mem_insert_of_mem hr_id⟩
  | apc _ _ _ _ _ hk => omega
  | disR _ _ _ w φ ψ hmem _ =>
    have hlab := (NonGenStep.disR (k := 0) w φ ψ hmem).labels_eq
    rcases or_mem_loopSub_mem (hinv.sub_closed hmem) with ⟨hφ, hψ, hφn, hψn⟩
    refine loopInv_sameTree hinv (Thread.genTree_snoc_nonGen _ _) hlab ?_
      (fun j hj ↦ by rw [hlab] at hj ⊢; exact hinv.ideal_root_child j hj)
      (fun _ hrep ↦ hrep.rel) ?_
    · intro x χ hχ; rw [Finset.mem_insert, Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq] at hχ
      exact hχ.elim (fun ⟨_, h⟩ ↦ h ▸ hφ) (fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h ▸ hψ) hinv.sub_closed)
    · intro j x hx; rw [Finset.mem_insert, Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq] at hx
      exact hx.elim (fun ⟨_, h'⟩ ↦ absurd h'.symm (hφn j))
        (fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ absurd h'.symm (hψn j)) id)
  | conRL _ _ _ _ _ _ _ hmem | conRR _ _ _ _ _ _ _ hmem =>
    exact absurd (hinv.sub_closed hmem) (not_mem_loopSub_unused (Or.inl ⟨_, _, rfl⟩))
  | diaR _ _ _ _ _ w u φ hmem hu _ =>
    have hlab := (NonGenStep.diaR (k := 0) w u φ hmem hu).labels_eq
    rcases dia_mem_loopSub_mem (hinv.sub_closed hmem) with ⟨hφ, hφn⟩
    refine loopInv_sameTree hinv (Thread.genTree_snoc_nonGen _ _) hlab ?_
      (fun j hj ↦ by rw [hlab] at hj ⊢; exact hinv.ideal_root_child j hj)
      (fun _ hrep ↦ hrep.rel) ?_
    · intro x χ hχ; rw [Finset.mem_insert, Prod.mk.injEq] at hχ
      exact hχ.elim (fun ⟨_, h⟩ ↦ h ▸ hφ) hinv.sub_closed
    · intro j x hx; rw [Finset.mem_insert, Prod.mk.injEq] at hx
      exact hx.elim (fun ⟨_, h'⟩ ↦ absurd h'.symm (hφn j)) id
  | agDiaLC _ _ _ _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hinv.sub_closed hmem) (not_mem_loopSub_unused (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  | permR _ _ _ _ _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hinv.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
  | boxR _ _ _ _ _ _ hmem =>
    exact absurd (hinv.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
  | oughtR _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hinv.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
  | d2 _ _ _ _ _ i u _ hu _ =>
    rcases hinv.has_rep with ⟨rep, hrep⟩
    have hu_T : u ∉ s.thread.genTree.vertices := fun h ↦ hu (hsubT h)
    refine ⟨hinv.sub_closed, ?_, ⟨fun j x ↦ if x = u then u else rep j x, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j ⟨x, _, hx_id⟩; rw [Finset.mem_insert, Prod.mk.injEq] at hx_id
      rcases hx_id with ⟨rfl, rfl⟩ | hx_id
      · refine ⟨x, mem_labels_insert_ideal.mpr (Or.inl rfl),
          by rw [Thread.genTree_snoc_d2]; exact GenTree.addEdge_parent_self h0_T hu_T,
          Finset.mem_insert_self _ _⟩
      · rcases hinv.ideal_root_child j ⟨x, lab_of_ideal hx_id, hx_id⟩ with ⟨r, hl, hp, hi⟩
        have hru : r ≠ u := fun h' ↦ hu (h' ▸ hl)
        refine ⟨r, mem_labels_insert_ideal.mpr (Or.inr hl),
          by rw [Thread.genTree_snoc_d2, GenTree.addEdge_parent_ne h0_T hu_T hru]; exact hp,
          Finset.mem_insert_of_mem hi⟩
    · intro j x hx; rw [Thread.genTree_snoc_d2, GenTree.addEdge_vertices h0_T hu_T]
      by_cases hxu : x = u
      · subst hxu; simp only [↓reduceIte]; exact Finset.mem_insert_self _ _
      · simp only [hxu, ↓reduceIte]
        exact (mem_labels_insert_ideal.mp hx).elim (fun h' ↦ absurd h' hxu)
          (fun hx' ↦ Finset.mem_insert_of_mem (hrep.mem j x hx'))
    · intro j a b hab
      have ha : a ≠ u := fun h' ↦ hu (h' ▸ lab_of_rel_l hab)
      have hb : b ≠ u := fun h' ↦ hu (h' ▸ lab_of_rel_r hab)
      simp only [ha, hb, ↓reduceIte]; exact hrep.rel j a b hab
    · intro j x hx
      rw [Thread.genTree_snoc_d2, GenTree.addEdge_vertices h0_T hu_T, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have hxu : x ≠ u := fun h' ↦ hu_T (h' ▸ hx)
        simp only [hxu, ↓reduceIte, Thread.genTree_snoc_d2]
        rw [GenTree.depth_addEdge_of_mem hT h0_T hu_T (hrep.mem j x (hsubT hx)),
            GenTree.depth_addEdge_of_mem hT h0_T hu_T hx]; exact hrep.depth_le j x hx
    · intro x hx
      rw [Thread.genTree_snoc_d2, GenTree.addEdge_vertices h0_T hu_T, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact ⟨0, by simp⟩
      · have hxu : x ≠ u := fun h' ↦ hu_T (h' ▸ hx)
        rcases hrep.self x hx with ⟨j, hj⟩; exact ⟨j, by simp [hxu, hj]⟩
    · intro j x hx; rcases hrep.var_lt j x hx with ⟨hx_v, hx_lt⟩
      have hxu : x ≠ u := fun h' ↦ hu_T (h' ▸ hx_v)
      simp only [hxu, ↓reduceIte, Thread.genTree_snoc_d2]
      refine ⟨by rw [GenTree.addEdge_vertices h0_T hu_T]; exact Finset.mem_insert_of_mem hx_v, ?_⟩
      rw [GenTree.depth_addEdge_of_mem hT h0_T hu_T (hrep.mem j x (hsubT hx_v)),
          GenTree.depth_addEdge_of_mem hT h0_T hu_T hx_v]; exact hx_lt
  | agBoxR _ _ _ i w v φ hmem _ _ hw_nioa hv _ =>
    have hφ : φ = .var i.1 := agBox_mem_loopSub_eq (hinv.sub_closed hmem); subst hφ
    exact loopInv_addChild_agBox hinv rfl (Thread.genTree_snoc_agBoxR _ _)
      (hcovT w (lab_of_gamma hmem) hw_nioa) hv
  | stitlc _ _ _ i v w z φ hmem _ _ _ hv_nioa hrel hz _ =>
    have hφ : φ = .var i.1 := agBox_mem_loopSub_eq (hinv.sub_closed hmem); subst hφ
    exact loopInv_addChild_agBox hinv rfl (Thread.genTree_snoc_stitlc _ _)
      (hcovT v (lab_of_rel_l hrel) hv_nioa) hz
  | ioaOp =>
    refine ⟨fun hχ ↦ by rw [ioaOp_gamma] at hχ; exact hinv.sub_closed hχ, ?_, ?_⟩
    · intro j ⟨x, _, hx_id⟩; rw [ioaOp_ideal] at hx_id
      rcases hinv.ideal_root_child j ⟨x, lab_of_ideal hx_id, hx_id⟩ with ⟨r, hr_lab, hr_par, hr_id⟩
      exact ⟨r, Sequent.labels_mono (ioaOp_subset s.Λ s.ioa) hr_lab,
        by rw [appendIoaOpThread_genTree]; exact hr_par, by rw [ioaOp_ideal]; exact hr_id⟩
    · dsimp only; rw [appendIoaOpThread_genTree]
      have hfold := repInv_ioaOpFold (state := (s.Λ, s.ioa))
        (ws := (unsatisfiedIoaTuples s.Λ s.ioa).toList) hsubT
        (fun w hw i ↦ ((isIoaTuple_iff _ _ _).mp
          (mem_unsatisfiedIoaTuples_iff.mp (Finset.mem_toList.mp hw)).1 i).1) hinv.has_rep
      rw [← ioaOp_def] at hfold; exact hfold

/-! ### Totality of `LitProveStep` and Infinite Execution `litProve_exec` -/

private theorem exists_unsat_ioaTuple_of_not_ioaSat {n k w₀ : ℕ} {φ₀ : Formula n}
    (s : LitSearchState n k w₀ φ₀) (h : ¬ IoaSequentSatisfied s.Λ s.ioa) :
    ∃ w : Fin n → ℕ, IsIoaTuple s.Λ s.ioa w ∧ ¬ IoaTupleSatisfied s.Λ s.ioa w := by
  by_contra hnone; apply h; rw [ioaSequentSatisfied_iff]; intro w hw
  have hrep : ∀ i : Fin n, ∃ v ∈ s.Λ.labels, v ∉ s.ioa ∧ RiPath s.Λ.rel i v (w i) := fun i ↦ by
    by_cases hi : w i ∈ s.ioa
    · rcases s.thread.ioa_predecessors (w i) hi with ⟨p, hp⟩
      exact ⟨p i, (hp i).1, (hp i).2.1, riPath_step (hp i).2.2⟩
    · exact ⟨w i, hw i, hi, riPath_refl _ _ _⟩
  choose v hv_lab hv_nioa hv_path using hrep
  have hvt : IsIoaTuple s.Λ s.ioa v := (isIoaTuple_iff _ _ _).mpr fun i ↦ ⟨hv_lab i, hv_nioa i⟩
  have hsat : IoaTupleSatisfied s.Λ s.ioa v := by by_contra hns; exact hnone ⟨v, hvt, hns⟩
  rcases (ioaTupleSatisfied_iff _ _ _).mp hsat with ⟨u, hu_lab, hu_ioa, hu_path⟩
  exact (ioaTupleSatisfied_iff _ _ _).mpr
    ⟨u, hu_lab, hu_ioa, fun i ↦ riPath_trans (riPath_symm (hv_path i)) (hu_path i)⟩

private theorem exists_litProveStep_of_loopInv (s : LitSearchState 2 0 0 loopFormula)
    (hinv : LoopInv s) :
    ∃ s' : LitSearchState 2 0 0 loopFormula, LitProveStep s s' ∧ LoopInv s' := by
  classical
  have ret : ∀ {s'}, LitProveStep s s' → ∃ t, LitProveStep s t ∧ LoopInv t :=
    fun h ↦ ⟨_, h, loopInv_step hinv h⟩
  have hid := loopInv_satCId hinv; have hns := loopInv_not_isStable hinv
  have hapc : SatCAPC 0 s.Λ := (satCAPC_iff 0 _).mpr fun hk ↦ absurd hk (by omega)
  have hcon : SatCCon s.Λ := (satCCon_iff _).mpr fun _ _ _ _ hm ↦
    absurd (hinv.sub_closed hm) (not_mem_loopSub_unused (Or.inl ⟨_, _, rfl⟩))
  have hagDia : SatCAgDia s.Λ := (satCAgDia_iff _).mpr fun _ _ _ _ _ _ hm _ ↦
    absurd (hinv.sub_closed hm) (not_mem_loopSub_unused (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  have hodi : SatCODi s.Λ := (satCODi_iff _).mpr fun _ _ _ _ _ _ hm _ ↦
    absurd (hinv.sub_closed hm) (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
  have hnoB : ∀ w φ, (w, .box φ) ∈ s.Λ.gamma → False := fun _ _ hm ↦
    not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))) (hinv.sub_closed hm)
  have hnoO : ∀ w i φ, (w, .ought i φ) ∈ s.Λ.gamma → False := fun _ _ _ hm ↦
    not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))) (hinv.sub_closed hm)
  have hbox : LitBoxGuardSat s.Λ := fun _ _ _ hm ↦ (hnoB _ _ hm).elim
  have hboxS : SatCBox s.Λ s.thread.genTree :=
    (satCBox_iff _ _).mpr fun _ _ _ hm ↦ (hnoB _ _ hm).elim
  have hoi : LitOiGuardSat s.Λ := fun _ _ _ _ hm ↦ (hnoO _ _ _ hm).elim
  have hoiS : SatCOi s.Λ s.thread.genTree :=
    (satCOi_iff _ _).mpr fun _ _ _ _ hm ↦ (hnoO _ _ _ hm).elim
  let fresh := max s.Λ.fresh (s.ioa.sup id + 1)
  have hfl : fresh ∉ s.Λ.labels := s.Λ.not_mem_labels_of_fresh_le (le_max_left _ _)
  have hfi : fresh ∉ s.ioa := fun hmem ↦ by
    have h1 : fresh ≤ s.ioa.sup id := Finset.le_sup (f := id) hmem
    have h2 : s.ioa.sup id + 1 ≤ fresh := le_max_right _ _
    omega
  by_cases href : SatCRef s.Λ
  · by_cases heuc : SatCEuc s.Λ
    · by_cases hd3 : SatCD3 s.Λ
      · have hrel : LitRelSat 0 s.Λ := ⟨href, heuc, hd3, hapc⟩
        by_cases hdis : SatCDis s.Λ
        · by_cases hdia : SatCDia s.Λ
          · have hng : LitNonGenSat 0 s.Λ := ⟨hrel, hdis, hcon, hdia, hagDia, hodi⟩
            by_cases hd2 : LitD2GuardSat s.Λ
            · have hpre : LitPreAgBoxSat 0 s.Λ := ⟨hng, hbox, hoi, hd2⟩
              by_cases hagBox : SatCAgBox s.Λ s.thread.genTree
              · have hd2S : SatCD2 s.Λ s.thread.genTree := (satCD2_iff _ _).mpr fun i ↦ by
                  rcases hinv.ideal_root_child i (hd2 i) with ⟨r, hr_lab, hr_par, hr_id⟩
                  exact ⟨r, hr_lab,
                    unblocked_of_parent_root (by rw [s.thread.genTree_root]; exact hr_par), hr_id⟩
                have hnioa : ¬ IoaSequentSatisfied s.Λ s.ioa := fun hioa ↦
                  hns ⟨hid, hdis, hcon, hdia, hboxS, hagDia, hagBox, href, heuc, hodi, hoiS,
                    hd2S, hd3, hapc, hioa⟩
                exact ret (.ioaOp hid hns hpre hagBox (exists_unsat_ioaTuple_of_not_ioaSat s hnioa))
              · rw [satCAgBox_iff] at hagBox; push Not at hagBox
                rcases hagBox with ⟨w, _, i, φ, hmem, hunb, hno⟩
                by_cases hw_ioa : w ∈ s.ioa
                · rcases s.thread.ioa_predecessors w hw_ioa with ⟨p, hp⟩
                  exact ret (.stitlc hid hns hpre i (p i) w fresh φ hmem hunb hno
                    hw_ioa (hp i).2.1 (hp i).2.2 hfl hfi)
                · exact ret (.agBoxR hid hns hpre i w fresh φ hmem hunb hno hw_ioa hfl hfi)
            · rw [litD2GuardSat_iff] at hd2; push Not at hd2; rcases hd2 with ⟨i, hno⟩
              exact ret (.d2 hid hns hng hbox hoi i fresh hno hfl hfi)
          · rw [satCDia_iff] at hdia; push Not at hdia
            rcases hdia with ⟨w, _, u, hu, φ, hmem, hnew⟩
            exact ret (.diaR hid hns hrel hdis hcon w u φ hmem hu hnew)
        · rw [satCDis_iff] at hdis; push Not at hdis; rcases hdis with ⟨w, _, φ, ψ, hmem, hnew⟩
          exact ret (.disR hid hns hrel w φ ψ hmem
            (if h1 : (w, φ) ∈ s.Λ.gamma then Or.inr (hnew h1) else Or.inl h1))
      · rw [satCD3_iff] at hd3; push Not at hd3
        rcases hd3 with ⟨w, _, u, _, i, hideal, hrel, hnew⟩
        exact ret (.d3 hid hns href heuc i w u hrel hideal hnew)
    · rw [satCEuc_iff] at heuc; push Not at heuc
      rcases heuc with ⟨w, _, u, _, v, _, i, hwu, hwv, hnew⟩
      exact ret (.euc hid hns href i w u v hwu hwv hnew)
  · rw [satCRef_iff] at href; push Not at href; rcases href with ⟨w, hw, i, hnew⟩
    exact ret (.ref hid hns i w hw hnew)

private noncomputable def litProveExecPack :
    (t : ℕ) → { s : LitSearchState 2 0 0 loopFormula // LoopInv s }
  | 0 => ⟨LitSearchState.init 2 0 0 loopFormula, loopInv_init⟩
  | t + 1 =>
    let prev := litProveExecPack t
    ⟨(exists_litProveStep_of_loopInv prev.1 prev.2).choose,
      (exists_litProveStep_of_loopInv prev.1 prev.2).choose_spec.2⟩

/-- Infinite priority-respecting execution of literal `Prove_2^0` (`alg:ProveDSk-logical`) on
`◇[0]p ∨ ◇[1]q` starting from `∅ ⇒ 0 : ◇[0]p ∨ ◇[1]q`. -/
noncomputable def litProve_exec (t : ℕ) : LitSearchState 2 0 0 loopFormula :=
  (litProveExecPack t).1

theorem litProve_exec_zero : litProve_exec 0 = LitSearchState.init 2 0 0 loopFormula := by rfl

theorem litProve_exec_step (t : ℕ) : LitProveStep (litProve_exec t) (litProve_exec (t + 1)) :=
  (exists_litProveStep_of_loopInv (litProveExecPack t).1 (litProveExecPack t).2).choose_spec.1

theorem litProve_exec_satCId (t : ℕ) : SatCId (litProve_exec t).Λ :=
  loopInv_satCId (litProveExecPack t).2

theorem litProve_exec_not_stable (t : ℕ) :
    ¬ IsStable 0 (litProve_exec t).Λ (litProve_exec t).thread.genTree (litProve_exec t).ioa :=
  loopInv_not_isStable (litProveExecPack t).2

/-! ### Unbounded Growth of Labels, `stitlcCount`, and `ioaOpCount` -/

private theorem litProveStep_subset {n k w₀ : ℕ} {φ₀ : Formula n}
    {s s' : LitSearchState n k w₀ φ₀} (h : LitProveStep s s') : s.Λ ⊆ s'.Λ := by
  cases h with
  | ref | euc | apc => exact Sequent.subset_mk (Finset.subset_insert _ _) le_rfl le_rfl
  | d3 | d2 => exact Sequent.subset_mk le_rfl (Finset.subset_insert _ _) le_rfl
  | disR | agDiaLC =>
    exact Sequent.subset_mk le_rfl le_rfl
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  | conRL | conRR | diaR | permR | boxR =>
    exact Sequent.subset_mk le_rfl le_rfl (Finset.subset_insert _ _)
  | oughtR => exact Sequent.subset_mk le_rfl (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  | agBoxR | stitlc =>
    exact Sequent.subset_mk (Finset.subset_insert _ _) le_rfl (Finset.subset_insert _ _)
  | ioaOp => exact ioaOp_subset _ _

private theorem litProveStep_verts_subset {n k w₀ : ℕ} {φ₀ : Formula n}
    {s s' : LitSearchState n k w₀ φ₀} (h : LitProveStep s s') :
    s.thread.genTree.vertices ⊆ s'.thread.genTree.vertices := by
  have hti := s.thread.genTree_invariants
  have hroot : w₀ ∈ s.thread.genTree.vertices :=
    Eq.mp (congrArg (· ∈ s.thread.genTree.vertices) s.thread.genTree_root) s.thread.genTree.root_mem
  cases h with
  | ref | euc | d3 | apc | disR | conRL | conRR | diaR | agDiaLC | permR =>
    rw [Thread.genTree_snoc_nonGen]
  | boxR _ _ _ _ _ _ _ _ hv _ =>
    rw [Thread.genTree_snoc_boxR, GenTree.addEdge_vertices hroot (fun hm ↦ hv (hti.2.1 hm))]
    exact Finset.subset_insert _ _
  | oughtR _ _ _ _ _ _ _ _ _ _ hv _ =>
    rw [Thread.genTree_snoc_oughtR, GenTree.addEdge_vertices hroot (fun hm ↦ hv (hti.2.1 hm))]
    exact Finset.subset_insert _ _
  | d2 _ _ _ _ _ _ _ _ hu _ =>
    rw [Thread.genTree_snoc_d2, GenTree.addEdge_vertices hroot (fun hm ↦ hu (hti.2.1 hm))]
    exact Finset.subset_insert _ _
  | agBoxR _ _ _ _ w _ _ hmem _ _ hw_nioa hv _ =>
    rw [Thread.genTree_snoc_agBoxR,
        GenTree.addEdge_vertices (hti.2.2.1 w (lab_of_gamma hmem) hw_nioa)
          (fun hm ↦ hv (hti.2.1 hm))]
    exact Finset.subset_insert _ _
  | stitlc _ _ _ _ v _ _ _ _ _ _ _ hv_nioa hrel hz _ =>
    rw [Thread.genTree_snoc_stitlc,
        GenTree.addEdge_vertices (hti.2.2.1 v (lab_of_rel_l hrel) hv_nioa)
          (fun hm ↦ hz (hti.2.1 hm))]
    exact Finset.subset_insert _ _
  | ioaOp => rw [appendIoaOpThread_genTree]

private theorem litProveStep_stitlc_le {n k w₀ : ℕ} {φ₀ : Formula n}
    {s s' : LitSearchState n k w₀ φ₀} (h : LitProveStep s s') :
    s.stitlcCount ≤ s'.stitlcCount := by cases h <;> dsimp <;> omega

private theorem litProveStep_ioaOp_le {n k w₀ : ℕ} {φ₀ : Formula n}
    {s s' : LitSearchState n k w₀ φ₀} (h : LitProveStep s s') :
    s.ioaOpCount ≤ s'.ioaOpCount := by cases h <;> dsimp <;> omega

private theorem litProveStep_stitlc_diff_le_labels {n k w₀ : ℕ} {φ₀ : Formula n}
    {s s' : LitSearchState n k w₀ φ₀} (h : LitProveStep s s') :
    s'.stitlcCount - s.stitlcCount ≤ s'.Λ.labels.card - s.Λ.labels.card := by
  have hsub := litProveStep_subset h
  have hmono : s.Λ.labels.card ≤ s'.Λ.labels.card := Finset.card_le_card (Sequent.labels_mono hsub)
  cases h with
  | stitlc _ _ _ _ _ _ z _ _ _ _ _ _ _ hz _ =>
    have hlt : s.Λ.labels.card <
        (Sequent.mk (insert _ s.Λ.rel) s.Λ.ideal (insert (z, _) s.Λ.gamma)).labels.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Sequent.labels_mono hsub, fun heq ↦ hz (heq ▸ mem_labels_insert_gamma.mpr (Or.inl rfl))⟩)
    dsimp at hlt ⊢; omega
  | _ => dsimp; omega

private theorem mono_of_step {α : Type} [Preorder α] (f : ℕ → α)
    (hstep : ∀ t, f t ≤ f (t + 1)) {a b : ℕ} (h : a ≤ b) : f a ≤ f b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hstep b)

private theorem litProve_exec_stitlc_mono {a b : ℕ} (h : a ≤ b) :
    (litProve_exec a).stitlcCount ≤ (litProve_exec b).stitlcCount :=
  mono_of_step _ (fun t ↦ litProveStep_stitlc_le (litProve_exec_step t)) h

private theorem litProve_exec_ioaOp_mono {a b : ℕ} (h : a ≤ b) :
    (litProve_exec a).ioaOpCount ≤ (litProve_exec b).ioaOpCount :=
  mono_of_step _ (fun t ↦ litProveStep_ioaOp_le (litProve_exec_step t)) h

private theorem litProve_exec_verts_mono {a b : ℕ} (h : a ≤ b) :
    (litProve_exec a).thread.genTree.vertices ⊆ (litProve_exec b).thread.genTree.vertices :=
  mono_of_step _ (fun t ↦ litProveStep_verts_subset (litProve_exec_step t)) h

private theorem litProve_exec_stitlc_le_labels (t : ℕ) :
    (litProve_exec t).stitlcCount ≤ (litProve_exec t).Λ.labels.card := by
  induction t with
  | zero => simp [litProve_exec_zero]
  | succ t ih =>
    have hstep := litProve_exec_step t
    have := litProveStep_stitlc_diff_le_labels hstep
    have := litProveStep_stitlc_le hstep
    have := Finset.card_le_card (Sequent.labels_mono (litProveStep_subset hstep))
    omega

private def atomCount {n : ℕ} (Λ : Sequent n) : ℕ :=
  Λ.rel.card + Λ.ideal.card + Λ.gamma.card

private theorem card_lt_insert₂ {α : Type} [DecidableEq α] {A : Finset α} {x y : α}
    (h : x ∉ A ∨ y ∉ A) : A.card < (insert x (insert y A)).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _), fun heq ↦
      h.elim (fun h1 ↦ h1 (heq ▸ Finset.mem_insert_self _ _))
        (fun h2 ↦ h2 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩)

private theorem atomCount_lt_of_step {s s' : LitSearchState 2 0 0 loopFormula}
    (h : LitProveStep s s') : atomCount s.Λ < atomCount s'.Λ := by
  have hins : ∀ {α : Type} [DecidableEq α] {A : Finset α} {x : α},
      x ∉ A → A.card < (insert x A).card := fun hx ↦ by
    rw [Finset.card_insert_of_notMem hx]; omega
  cases h with
  | ref _ _ _ _ _ hnew | euc _ _ _ _ _ _ _ _ _ hnew | d3 _ _ _ _ _ _ _ _ _ hnew
  | diaR _ _ _ _ _ _ _ _ _ _ hnew | permR _ _ _ _ _ _ _ _ _ _ _ _ _ hnew =>
    have := hins hnew; dsimp [atomCount]; omega
  | apc _ _ _ _ _ hk => omega
  | disR _ _ _ _ _ _ _ hnew | agDiaLC _ _ _ _ _ _ _ _ _ _ _ _ hnew =>
    have := card_lt_insert₂ hnew; dsimp [atomCount]; omega
  | conRL _ _ _ _ _ _ _ _ hnew => have := hins hnew.1; dsimp [atomCount]; omega
  | conRR _ _ _ _ _ _ _ _ hnew => have := hins hnew.2; dsimp [atomCount]; omega
  | boxR _ _ _ _ v φ _ _ hv _ =>
    have := hins (x := (v, φ)) (fun hm ↦ hv (lab_of_gamma hm)); dsimp [atomCount]; omega
  | oughtR _ _ _ _ i _ v φ _ _ hv _ =>
    have := hins (x := (v, φ)) (fun hm ↦ hv (lab_of_gamma hm))
    have := Finset.card_le_card (Finset.subset_insert (i, v) s.Λ.ideal)
    dsimp [atomCount]; omega
  | d2 _ _ _ _ _ i u _ hu _ =>
    have := hins (x := (i, u)) (fun hm ↦ hu (lab_of_ideal hm)); dsimp [atomCount]; omega
  | agBoxR _ _ _ i w v φ _ _ _ _ hv _ | stitlc _ _ _ i w _ v φ _ _ _ _ _ _ hv _ =>
    have := hins (x := (v, φ)) (fun hm ↦ hv (lab_of_gamma hm))
    have := Finset.card_le_card (Finset.subset_insert (i, w, v) s.Λ.rel)
    dsimp [atomCount]; omega
  | ioaOp _ _ _ _ hunsat =>
    rcases hunsat with ⟨w, hwt, hwns⟩
    have hne : (unsatisfiedIoaTuples s.Λ s.ioa).toList ≠ [] := fun hemp ↦ by
      have hm : w ∈ (unsatisfiedIoaTuples s.Λ s.ioa).toList :=
        Finset.mem_toList.mpr (mem_unsatisfiedIoaTuples_iff.mpr ⟨hwt, hwns⟩)
      rw [hemp] at hm; cases hm
    cases hlist : (unsatisfiedIoaTuples s.Λ s.ioa).toList with
    | nil => exact absurd hlist hne
    | cons w₀ ws' =>
      let u := ioaOpStepLabel (s.Λ, s.ioa)
      have hrel_mem : ((0 : Fin 2), w₀ 0, u) ∈ (ioaOp s.Λ s.ioa).1.rel := by
        rw [ioaOp_def, hlist, ioaOpFold_cons]
        exact Sequent.subset_rel (ioaOpFold_subset _ ws')
          (by rw [ioaOpStep_rel]; exact Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩))
      have hrel_nmem : ((0 : Fin 2), w₀ 0, u) ∉ s.Λ.rel := fun hm ↦
        ioaOpStepLabel_not_mem_labels (s.Λ, s.ioa) (lab_of_rel_r hm)
      have hlt : s.Λ.rel.card < (ioaOp s.Λ s.ioa).1.rel.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Sequent.subset_rel (ioaOp_subset s.Λ s.ioa), fun heq ↦ hrel_nmem (heq ▸ hrel_mem)⟩)
      dsimp [atomCount]; rw [ioaOp_ideal, ioaOp_gamma]; omega

private theorem atomCount_le_of_labels {Λ : Sequent 2} {L : Finset ℕ}
    (hL : Λ.labels = L) (hsub : ∀ {w φ}, (w, φ) ∈ Λ.gamma → φ ∈ loopFormula.subformulas) :
    atomCount Λ ≤ 2 * (L.card * L.card) + 2 * L.card + L.card * loopFormula.subformulas.card := by
  have c1 : Λ.rel.card ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ (L ×ˢ L)).card :=
    Finset.card_le_card fun ⟨i, a, b⟩ h ↦ Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_product.mpr ⟨hL ▸ lab_of_rel_l h, hL ▸ lab_of_rel_r h⟩⟩
  have c2 : Λ.ideal.card ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ L).card :=
    Finset.card_le_card fun ⟨i, a⟩ h ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ i, hL ▸ lab_of_ideal h⟩
  have c3 : Λ.gamma.card ≤ (L ×ˢ loopFormula.subformulas).card :=
    Finset.card_le_card fun ⟨a, φ⟩ h ↦ Finset.mem_product.mpr ⟨hL ▸ lab_of_gamma h, hsub h⟩
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at c1 c2 c3
  dsimp [atomCount]; omega

private theorem labels_cannot_stabilize (t₀ : ℕ) :
    ¬ ∀ t ≥ t₀, (litProve_exec t).Λ.labels = (litProve_exec t₀).Λ.labels := by
  intro hstab
  set L := (litProve_exec t₀).Λ.labels
  set B := 2 * (L.card * L.card) + 2 * L.card + L.card * loopFormula.subformulas.card
  have hgrow : ∀ m : ℕ,
      atomCount (litProve_exec t₀).Λ + m ≤ atomCount (litProve_exec (t₀ + m)).Λ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hadd : t₀ + (m + 1) = t₀ + m + 1 := by omega
      rw [hadd]; have := atomCount_lt_of_step (litProve_exec_step (t₀ + m)); omega
  have hle := atomCount_le_of_labels (hstab (t₀ + (B + 1)) (by omega))
    (litProveExecPack (t₀ + (B + 1))).2.sub_closed
  have hge := hgrow (B + 1); omega

private theorem exists_stabilize_of_mono_bounded (f : ℕ → ℕ) (hmono : ∀ t, f t ≤ f (t + 1))
    (C : ℕ) (hbdd : ∀ t, f t ≤ C) : ∃ t₀, ∀ t ≥ t₀, f t = f t₀ := by
  classical
  let S : Finset ℕ := (Finset.range (C + 1)).filter (fun k ↦ ∃ t, f t = k)
  have hne : S.Nonempty := ⟨f 0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd 0)), 0, rfl⟩⟩
  let m := S.max' hne
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hne)).2 with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have h1 : m ≤ f t := by dsimp only [m]; rw [← ht₀]; exact mono_of_step f hmono ht
  have h2 : f t ≤ m := Finset.le_max' S (f t)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd t)), t, rfl⟩)
  omega

private def TagWitness (Λ : Sequent 2) (T : GenTree) (u : ℕ) : Fin 4 → Prop
  | ⟨0, _⟩ => (0, u) ∈ Λ.ideal
  | ⟨1, _⟩ => (1, u) ∈ Λ.ideal
  | ⟨2, _⟩ => ∃ p, T.parent u = some p ∧ (0, p, u) ∈ Λ.rel ∧ (u, .var 0) ∈ Λ.gamma
  | ⟨3, _⟩ => ∃ p, T.parent u = some p ∧ (1, p, u) ∈ Λ.rel ∧ (u, .var 1) ∈ Λ.gamma

private theorem tagWitness_mono {Λ₁ Λ₂ : Sequent 2} {T₁ T₂ : GenTree} {u : ℕ} {t : Fin 4}
    (hsub : Λ₁ ⊆ Λ₂) (hpar : T₂.parent u = T₁.parent u) (hw : TagWitness Λ₁ T₁ u t) :
    TagWitness Λ₂ T₂ u t := by
  match t with
  | ⟨0, _⟩ | ⟨1, _⟩ => exact Sequent.subset_ideal hsub hw
  | ⟨2, _⟩ | ⟨3, _⟩ =>
    rcases hw with ⟨p, hp, hr, hg⟩
    exact ⟨p, hpar.trans hp, Sequent.subset_rel hsub hr, Sequent.subset_gamma hsub hg⟩

private structure NoStitlcInv (V₁ : Finset ℕ) (D₀ : ℕ)
    (s : LitSearchState 2 0 0 loopFormula) : Prop where
  depth_le : ∀ v ∈ s.thread.genTree.vertices, s.thread.genTree.depth v ≤ D₀
  has_tag : ∃ tag : ℕ → Fin 4,
    (∀ u ∈ s.thread.genTree.vertices \ V₁, TagWitness s.Λ s.thread.genTree u (tag u)) ∧
    (∀ u ∈ s.thread.genTree.vertices \ V₁, ∀ v ∈ s.thread.genTree.vertices \ V₁,
      s.thread.genTree.parent u = s.thread.genTree.parent v → tag u = tag v → u = v)

private theorem tag_inj_addEdge {V₁ : Finset ℕ} {T : GenTree} {p u : ℕ} {tag : ℕ → Fin 4}
    {t : Fin 4} (hp : p ∈ T.vertices) (hu : u ∉ T.vertices)
    (hinj : ∀ x ∈ T.vertices \ V₁, ∀ y ∈ T.vertices \ V₁,
      T.parent x = T.parent y → tag x = tag y → x = y)
    (hcontra : ∀ z ∈ T.vertices \ V₁, T.parent z = some p → tag z ≠ t) :
    ∀ x ∈ (T.addEdge p u).vertices \ V₁, ∀ y ∈ (T.addEdge p u).vertices \ V₁,
      (T.addEdge p u).parent x = (T.addEdge p u).parent y →
      (if x = u then t else tag x) = (if y = u then t else tag y) → x = y := by
  intro x hx y hy hpar hteq
  rw [Finset.mem_sdiff, GenTree.addEdge_vertices hp hu, Finset.mem_insert] at hx hy
  rcases hx.1 with hxu | hx_old
  · subst x; rcases hy.1 with hyu | hy_old
    · exact hyu.symm
    · have hyu : y ≠ u := fun h' ↦ hu (h' ▸ hy_old)
      rw [GenTree.addEdge_parent_self hp hu, GenTree.addEdge_parent_ne hp hu hyu] at hpar
      simp only [↓reduceIte, hyu] at hteq
      exact absurd hteq.symm (hcontra y (Finset.mem_sdiff.mpr ⟨hy_old, hy.2⟩) hpar.symm)
  · rcases hy.1 with hyu | hy_old
    · subst y; have hxu : x ≠ u := fun h' ↦ hu (h' ▸ hx_old)
      rw [GenTree.addEdge_parent_self hp hu, GenTree.addEdge_parent_ne hp hu hxu] at hpar
      simp only [↓reduceIte, hxu] at hteq
      exact absurd hteq (hcontra x (Finset.mem_sdiff.mpr ⟨hx_old, hx.2⟩) hpar)
    · have hxu : x ≠ u := fun h' ↦ hu (h' ▸ hx_old)
      have hyu : y ≠ u := fun h' ↦ hu (h' ▸ hy_old)
      rw [GenTree.addEdge_parent_ne hp hu hxu, GenTree.addEdge_parent_ne hp hu hyu] at hpar
      simp only [hxu, hyu, ↓reduceIte] at hteq
      exact hinj x (Finset.mem_sdiff.mpr ⟨hx_old, hx.2⟩)
        y (Finset.mem_sdiff.mpr ⟨hy_old, hy.2⟩) hpar hteq

private theorem noStitlcInv_step {V₁ : Finset ℕ} {D₀ : ℕ}
    {s s' : LitSearchState 2 0 0 loopFormula}
    (hD : 2 ^ (2 + loopFormula.subformulas.card) + 1 ≤ D₀)
    (hloop : LoopInv s) (hstep : LitProveStep s s')
    (hno_stitlc : s'.stitlcCount = s.stitlcCount)
    (hinv : NoStitlcInv V₁ D₀ s) : NoStitlcInv V₁ D₀ s' := by
  have hti := s.thread.genTree_invariants
  have hT := hti.1; have hsubT := hti.2.1; have hcovT := hti.2.2.1
  have h0_T : 0 ∈ s.thread.genTree.vertices := root_mem_vertices_zero
  rcases hinv.has_tag with ⟨tag, htag_wit, htag_inj⟩
  have hsubΛ := litProveStep_subset hstep
  have hpres_same : ∀ (hTeq : s'.thread.genTree = s.thread.genTree), NoStitlcInv V₁ D₀ s' := by
    intro hTeq
    refine ⟨fun v hv ↦ hTeq ▸ hinv.depth_le v (hTeq ▸ hv), ⟨tag, ?_, ?_⟩⟩
    · intro u hu; rw [hTeq] at hu ⊢; exact tagWitness_mono hsubΛ rfl (htag_wit u hu)
    · intro u hu v hv; rw [hTeq] at hu hv ⊢; exact htag_inj u hu v hv
  cases hstep with
  | ref | euc | d3 | disR | conRL | conRR | diaR | agDiaLC | permR =>
    exact hpres_same (Thread.genTree_snoc_nonGen _ _)
  | apc _ _ _ _ _ hk => omega
  | boxR _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
  | oughtR _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
  | ioaOp => exact hpres_same (appendIoaOpThread_genTree _)
  | stitlc => dsimp at hno_stitlc; omega
  | d2 _ _ _ _ _ i u hno hu _ =>
    have hu_T : u ∉ s.thread.genTree.vertices := fun hm ↦ hu (hsubT hm)
    refine ⟨?_, ⟨fun x ↦ if x = u then ⟨i.1, by omega⟩ else tag x, ?_, ?_⟩⟩
    · intro v hv
      rw [Thread.genTree_snoc_d2, GenTree.addEdge_vertices h0_T hu_T, Finset.mem_insert] at hv
      rcases hv with hvu | hv
      · subst v; have := Nat.one_le_two_pow (n := 2 + loopFormula.subformulas.card)
        rw [Thread.genTree_snoc_d2, GenTree.depth_addEdge_self hT h0_T hu_T, depth_zero_eq_zero]
        omega
      · rw [Thread.genTree_snoc_d2, GenTree.depth_addEdge_of_mem hT h0_T hu_T hv]
        exact hinv.depth_le v hv
    · intro x hx
      rw [Finset.mem_sdiff, Thread.genTree_snoc_d2, GenTree.addEdge_vertices h0_T hu_T,
          Finset.mem_insert] at hx
      rcases hx.1 with hxu | hx_old
      · subst x; simp only [↓reduceIte]
        match i with | ⟨0, _⟩ | ⟨1, _⟩ => exact Finset.mem_insert_self _ _
      · have hxu : x ≠ u := fun h' ↦ hu_T (h' ▸ hx_old); simp only [hxu, ↓reduceIte]
        exact tagWitness_mono hsubΛ
          (by rw [Thread.genTree_snoc_d2, GenTree.addEdge_parent_ne h0_T hu_T hxu])
          (htag_wit x (Finset.mem_sdiff.mpr ⟨hx_old, hx.2⟩))
    · dsimp only; rw [Thread.genTree_snoc_d2]
      refine tag_inj_addEdge h0_T hu_T htag_inj fun z hz _ htz ↦ ?_
      have hw := htag_wit z hz; rw [htz] at hw
      match i with | ⟨0, _⟩ | ⟨1, _⟩ => exact hno z (hsubT (Finset.mem_sdiff.mp hz).1) hw
  | agBoxR _ _ _ i w v φ hmem hunb hno hw_nioa hv _ =>
    have hφ : φ = .var i.1 := agBox_mem_loopSub_eq (hloop.sub_closed hmem); subst hφ
    have hw_T : w ∈ s.thread.genTree.vertices := hcovT w (lab_of_gamma hmem) hw_nioa
    have hv_T : v ∉ s.thread.genTree.vertices := fun hm ↦ hv (hsubT hm)
    have hw_depth := unblocked_depth_le hT hloop.sub_closed hw_T hunb
    refine ⟨?_, ⟨fun x ↦ if x = v then ⟨2 + i.1, by omega⟩ else tag x, ?_, ?_⟩⟩
    · intro x hx
      rw [Thread.genTree_snoc_agBoxR, GenTree.addEdge_vertices hw_T hv_T, Finset.mem_insert] at hx
      rcases hx with hxv | hx
      · subst x; rw [Thread.genTree_snoc_agBoxR, GenTree.depth_addEdge_self hT hw_T hv_T]; omega
      · rw [Thread.genTree_snoc_agBoxR, GenTree.depth_addEdge_of_mem hT hw_T hv_T hx]
        exact hinv.depth_le x hx
    · intro x hx
      rw [Finset.mem_sdiff, Thread.genTree_snoc_agBoxR, GenTree.addEdge_vertices hw_T hv_T,
          Finset.mem_insert] at hx
      rcases hx.1 with hxv | hx_old
      · subst x; simp only [↓reduceIte]
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ =>
          exact ⟨w, by rw [Thread.genTree_snoc_agBoxR]; exact GenTree.addEdge_parent_self hw_T hv_T,
            Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · have hxv : x ≠ v := fun h' ↦ hv_T (h' ▸ hx_old); simp only [hxv, ↓reduceIte]
        exact tagWitness_mono hsubΛ
          (by rw [Thread.genTree_snoc_agBoxR, GenTree.addEdge_parent_ne hw_T hv_T hxv])
          (htag_wit x (Finset.mem_sdiff.mpr ⟨hx_old, hx.2⟩))
    · dsimp only; rw [Thread.genTree_snoc_agBoxR]
      refine tag_inj_addEdge hw_T hv_T htag_inj fun z hz hzpar htz ↦ ?_
      have hw := htag_wit z hz; rw [htz] at hw
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ =>
        rcases hw with ⟨p, hp, hr, hg⟩
        rw [hzpar, Option.some.injEq] at hp; subst hp
        exact hno z (hsubT (Finset.mem_sdiff.mp hz).1) hr hg

private def levelBound (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => c + 4 * levelBound c d

private theorem verts_card_bounded_of_noStitlcInv {V₁ : Finset ℕ} {D₀ : ℕ}
    {s : LitSearchState 2 0 0 loopFormula} (hinv : NoStitlcInv V₁ D₀ s) :
    s.thread.genTree.vertices.card ≤
      ∑ d ∈ Finset.range (D₀ + 1), levelBound V₁.card d := by
  let T := s.thread.genTree
  have hT : T.IsTree := s.thread.genTree_isTree
  rcases hinv.has_tag with ⟨tag, _, htag_inj⟩
  have hlevel : ∀ d : ℕ, (T.vertices.filter (fun v ↦ T.depth v = d)).card ≤
      levelBound V₁.card d := by
    intro d
    induction d with
    | zero =>
      have hsub0 : T.vertices.filter (fun v ↦ T.depth v = 0) ⊆ {T.root} := by
        intro v hv; rw [Finset.mem_filter] at hv; rw [Finset.mem_singleton]
        rcases Relation.ReflTransGen.cases_tail (((T.isTree_iff).mp hT).2 v hv.1) with
          rfl | ⟨p, _, hp⟩
        · rfl
        · have := GenTree.depth_eq_succ_of_parent hT hp; omega
      exact (Finset.card_le_card hsub0).trans (by simp [levelBound])
    | succ d ih =>
      let A := T.vertices.filter (fun v ↦ T.depth v = d + 1)
      let Aold := A ∩ V₁
      let Anew := A \ V₁
      have hsplit : A.card ≤ Aold.card + Anew.card :=
        (Finset.card_le_card fun x hx ↦
          if hx1 : x ∈ V₁ then Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩)
          else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)).trans
            (Finset.card_union_le _ _)
      have hold : Aold.card ≤ V₁.card := Finset.card_le_card Finset.inter_subset_right
      let B := (T.vertices.filter (fun p ↦ T.depth p = d)).image some ×ˢ
        (Finset.univ : Finset (Fin 4))
      have hmaps : ∀ u ∈ Anew, (T.parent u, tag u) ∈ B := by
        intro u hu
        have huA := (Finset.mem_sdiff.mp hu).1
        have hu_v := (Finset.mem_filter.mp huA).1
        have hu_d := (Finset.mem_filter.mp huA).2
        rcases Relation.ReflTransGen.cases_tail (((T.isTree_iff).mp hT).2 u hu_v) with
          rfl | ⟨p, _, hp⟩
        · have := GenTree.depth_root T; omega
        · have hp_d : T.depth p = d := by have := GenTree.depth_eq_succ_of_parent hT hp; omega
          rw [hp]
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨(T.parent_mem hp).2, hp_d⟩, rfl⟩, Finset.mem_univ _⟩
      have hinj : Set.InjOn (fun u ↦ (T.parent u, tag u)) (Anew : Set ℕ) := by
        intro u hu v hv heq
        simp only [Finset.mem_coe, Anew, A, Finset.mem_sdiff, Finset.mem_filter] at hu hv
        rw [Prod.mk.injEq] at heq
        exact htag_inj u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2⟩)
          v (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2⟩) heq.1 heq.2
      have hnew : Anew.card ≤ 4 * levelBound V₁.card d := by
        have h1 : Anew.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
        have h2 : B.card ≤ (T.vertices.filter (fun p ↦ T.depth p = d)).card * 4 := by
          simp only [B, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right 4 Finset.card_image_le
        omega
      dsimp only [A, Aold, Anew, levelBound] at hsplit hold hnew ⊢; omega
  have hcov : T.vertices ⊆ (Finset.range (D₀ + 1)).biUnion
      (fun d ↦ T.vertices.filter (fun v ↦ T.depth v = d)) := fun v hv ↦
    Finset.mem_biUnion.mpr ⟨T.depth v,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hinv.depth_le v hv)),
      Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  exact (Finset.card_le_card hcov).trans
    ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d _ ↦ hlevel d))

private theorem addEdge_verts_ne {T : GenTree} {p u : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) :
    (T.addEdge p u).vertices ≠ T.vertices := fun heq ↦ by
  have h1 := congrArg Finset.card heq
  rw [GenTree.addEdge_vertices hp hu, Finset.card_insert_of_notMem hu] at h1; omega

private theorem litProveStep_sameVerts_cases {s s' : LitSearchState 2 0 0 loopFormula}
    (hloop : LoopInv s) (hstep : LitProveStep s s')
    (hveq : s'.thread.genTree.vertices = s.thread.genTree.vertices) :
    (s'.Λ.labels = s.Λ.labels ∧ s'.ioa = s.ioa) ∨
      (¬ IoaSequentSatisfied s.Λ s.ioa ∧ IoaSequentSatisfied s'.Λ s'.ioa) := by
  have hti := s.thread.genTree_invariants
  cases hstep with
  | ref _ _ i w hw _ => exact Or.inl ⟨(NonGenStep.ref (k := 0) i w hw).labels_eq, rfl⟩
  | euc _ _ _ i w u v hwu hwv _ =>
    exact Or.inl ⟨(NonGenStep.euc (k := 0) i w u v hwu hwv).labels_eq, rfl⟩
  | d3 _ _ _ _ i w u hrel hideal _ =>
    exact Or.inl ⟨(NonGenStep.d3 (k := 0) i w u hrel hideal).labels_eq, rfl⟩
  | apc _ _ _ _ _ hk => omega
  | disR _ _ _ w φ ψ hmem _ =>
    exact Or.inl ⟨(NonGenStep.disR (k := 0) w φ ψ hmem).labels_eq, rfl⟩
  | conRL _ _ _ _ _ _ _ hmem | conRR _ _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem) (not_mem_loopSub_unused (Or.inl ⟨_, _, rfl⟩))
  | diaR _ _ _ _ _ w u φ hmem hu _ =>
    exact Or.inl ⟨(NonGenStep.diaR (k := 0) w u φ hmem hu).labels_eq, rfl⟩
  | agDiaLC _ _ _ _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem) (not_mem_loopSub_unused (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  | permR _ _ _ _ _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
  | boxR _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
  | oughtR _ _ _ _ _ _ _ _ hmem =>
    exact absurd (hloop.sub_closed hmem)
      (not_mem_loopSub_unused (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
  | d2 _ _ _ _ _ _ u _ hu _ =>
    rw [Thread.genTree_snoc_d2] at hveq
    exact absurd hveq (addEdge_verts_ne root_mem_vertices_zero (fun hm ↦ hu (hti.2.1 hm)))
  | agBoxR _ _ _ _ w v _ hmem _ _ hw_nioa hv _ =>
    rw [Thread.genTree_snoc_agBoxR] at hveq
    exact absurd hveq
      (addEdge_verts_ne (hti.2.2.1 w (lab_of_gamma hmem) hw_nioa) (fun hm ↦ hv (hti.2.1 hm)))
  | stitlc _ _ _ _ v _ z _ _ _ _ _ hv_nioa hrel hz _ =>
    rw [Thread.genTree_snoc_stitlc] at hveq
    exact absurd hveq
      (addEdge_verts_ne (hti.2.2.1 v (lab_of_rel_l hrel) hv_nioa) (fun hm ↦ hz (hti.2.1 hm)))
  | ioaOp _ _ _ _ hunsat =>
    refine Or.inr ⟨fun hsat ↦ ?_, ioaOp_satisfied (by omega) _ _ fun u hu _ i ↦ ?_⟩
    · rcases hunsat with ⟨w, hwt, hwns⟩
      exact hwns ((ioaSequentSatisfied_iff _ _).mp hsat w
        (fun i ↦ ((isIoaTuple_iff _ _ _).mp hwt i).1))
    · rcases s.thread.ioa_predecessors u hu with ⟨p, hp⟩
      exact ⟨p i, (hp i).1, (hp i).2.1, riPath_step (hp i).2.2⟩

private theorem stitlcCount_unbounded :
    ∀ M : ℕ, ∃ t : ℕ, M ≤ (litProve_exec t).stitlcCount := by
  by_contra h; push Not at h; rcases h with ⟨M, hM⟩
  rcases exists_stabilize_of_mono_bounded (fun t ↦ (litProve_exec t).stitlcCount)
    (fun t ↦ litProve_exec_stitlc_mono (Nat.le_succ t)) M (fun t ↦ Nat.le_of_lt (hM t))
    with ⟨t₁, ht₁⟩
  let V₁ := (litProve_exec t₁).thread.genTree.vertices
  let D₀ := max (2 ^ (2 + loopFormula.subformulas.card) + 1)
    (V₁.sup (litProve_exec t₁).thread.genTree.depth)
  have hinv_all : ∀ m : ℕ, NoStitlcInv V₁ D₀ (litProve_exec (t₁ + m)) := fun m ↦ by
    induction m with
    | zero =>
      simpa using (⟨fun v hv ↦ le_trans (Finset.le_sup hv) (le_max_right _ _),
        ⟨fun _ ↦ 0, fun _ hu ↦ by simp [V₁] at hu, fun _ hu ↦ by simp [V₁] at hu⟩⟩ :
          NoStitlcInv V₁ D₀ (litProve_exec t₁))
    | succ m ih =>
      rw [← Nat.add_assoc]
      exact noStitlcInv_step (le_max_left _ _) (litProveExecPack (t₁ + m)).2
        (litProve_exec_step (t₁ + m))
        ((ht₁ (t₁ + m + 1) (by omega)).trans (ht₁ (t₁ + m) (by omega)).symm) ih
  let C_V := ∑ d ∈ Finset.range (D₀ + 1), levelBound V₁.card d
  rcases exists_stabilize_of_mono_bounded
    (fun m ↦ (litProve_exec (t₁ + m)).thread.genTree.vertices.card)
    (fun m ↦ Finset.card_le_card (litProveStep_verts_subset (litProve_exec_step (t₁ + m))))
    C_V (fun m ↦ verts_card_bounded_of_noStitlcInv (hinv_all m)) with ⟨m₂, hm₂⟩
  set t₂ := t₁ + m₂
  have hverts_eq : ∀ t ≥ t₂, (litProve_exec t).thread.genTree.vertices =
      (litProve_exec t₂).thread.genTree.vertices := fun t ht ↦ by
    have hcard : (litProve_exec t).thread.genTree.vertices.card =
        (litProve_exec t₂).thread.genTree.vertices.card := by
      have hm := hm₂ (t - t₁) (by omega)
      have hadd : t₁ + (t - t₁) = t := by omega
      rwa [hadd] at hm
    exact (Finset.eq_of_subset_of_card_le (litProve_exec_verts_mono ht) (by omega)).symm
  have hveq_step : ∀ k ≥ t₂, (litProve_exec (k + 1)).thread.genTree.vertices =
      (litProve_exec k).thread.genTree.vertices := fun k hk ↦
    (hverts_eq (k + 1) (by omega)).trans (hverts_eq k hk).symm
  by_cases hioa_ev : ∃ t₃ ≥ t₂, IoaSequentSatisfied (litProve_exec t₃).Λ (litProve_exec t₃).ioa
  · rcases hioa_ev with ⟨t₃, ht₃_ge, hsat₃⟩
    have hstab_all : ∀ m : ℕ, (litProve_exec (t₃ + m)).Λ.labels = (litProve_exec t₃).Λ.labels ∧
        IoaSequentSatisfied (litProve_exec (t₃ + m)).Λ (litProve_exec (t₃ + m)).ioa := fun m ↦ by
      induction m with
      | zero => exact ⟨rfl, hsat₃⟩
      | succ m ih =>
        rw [← Nat.add_assoc]
        rcases litProveStep_sameVerts_cases (litProveExecPack (t₃ + m)).2
            (litProve_exec_step (t₃ + m)) (hveq_step (t₃ + m) (by omega)) with
          ⟨hlab, hioa⟩ | ⟨hnsat, _⟩
        · refine ⟨hlab.trans ih.1, (ioaSequentSatisfied_iff _ _).mpr fun w hw ↦ ?_⟩
          rw [hlab] at hw
          rcases (ioaTupleSatisfied_iff _ _ _).mp ((ioaSequentSatisfied_iff _ _).mp ih.2 w hw) with
            ⟨u, hu_lab, hu_ioa, hu_path⟩
          exact (ioaTupleSatisfied_iff _ _ _).mpr
            ⟨u, hlab.symm ▸ hu_lab, hioa.symm ▸ hu_ioa, fun i ↦
              riPath_mono (Sequent.subset_rel (litProveStep_subset (litProve_exec_step (t₃ + m))))
                (hu_path i)⟩
        · exact absurd ih.2 hnsat
    exact labels_cannot_stabilize t₃ fun t ht ↦ by
      have hadd : t₃ + (t - t₃) = t := by omega
      rw [← hadd]; exact (hstab_all (t - t₃)).1
  · push Not at hioa_ev
    have hstab_all : ∀ m : ℕ, (litProve_exec (t₂ + m)).Λ.labels = (litProve_exec t₂).Λ.labels :=
      fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [← Nat.add_assoc]
          rcases litProveStep_sameVerts_cases (litProveExecPack (t₂ + m)).2
              (litProve_exec_step (t₂ + m)) (hveq_step (t₂ + m) (by omega)) with
            ⟨hlab, _⟩ | ⟨_, hsat⟩
          · exact hlab.trans ih
          · exact absurd hsat (hioa_ev (t₂ + m + 1) (by omega))
    exact labels_cannot_stabilize t₂ fun t ht ↦ by
      have hadd : t₂ + (t - t₂) = t := by omega
      rw [← hadd]; exact hstab_all (t - t₂)

private theorem litProveStep_ioa_eq_of_count_eq {n k w₀ : ℕ} {φ₀ : Formula n}
    {s s' : LitSearchState n k w₀ φ₀} (h : LitProveStep s s')
    (hcnt : s'.ioaOpCount = s.ioaOpCount) : s'.ioa = s.ioa := by
  cases h with | ioaOp => dsimp at hcnt; omega | _ => rfl

private noncomputable def satPairs (I : Finset ℕ) (Λ : Sequent 2) : Finset (ℕ × Fin 2) := by
  classical
  exact (I ×ˢ (Finset.univ : Finset (Fin 2))).filter fun p ↦
    ∃ v z, (p.2, v, p.1) ∈ Λ.rel ∧ (p.2, v, z) ∈ Λ.rel ∧ (z, .var p.2.1) ∈ Λ.gamma

private theorem satPairs_mono {I : Finset ℕ} {Λ₁ Λ₂ : Sequent 2} (hsub : Λ₁ ⊆ Λ₂) :
    satPairs I Λ₁ ⊆ satPairs I Λ₂ := by
  classical
  intro p hp; simp only [satPairs, Finset.mem_filter] at hp ⊢
  rcases hp with ⟨hpI, v, z, h1, h2, h3⟩
  exact ⟨hpI, v, z, Sequent.subset_rel hsub h1, Sequent.subset_rel hsub h2,
    Sequent.subset_gamma hsub h3⟩

private theorem litProveStep_satPairs_step {I : Finset ℕ}
    {s s' : LitSearchState 2 0 0 loopFormula}
    (hloop : LoopInv s) (hioa : s.ioa = I) (hstep : LitProveStep s s') :
    s'.stitlcCount - s.stitlcCount ≤ (satPairs I s'.Λ).card - (satPairs I s.Λ).card := by
  classical
  have hsub := litProveStep_subset hstep
  have hmono : (satPairs I s.Λ).card ≤ (satPairs I s'.Λ).card :=
    Finset.card_le_card (satPairs_mono hsub)
  cases hstep with
  | stitlc _ _ hpre i v w z φ hmem _ hno hw_ioa _ hrel _ _ =>
    have hφ : φ = .var i.1 := agBox_mem_loopSub_eq (hloop.sub_closed hmem); subst hφ
    have hnot_mem : (w, i) ∉ satPairs I s.Λ := fun hpm ↦ by
      simp only [satPairs, Finset.mem_filter] at hpm
      rcases hpm.2 with ⟨v', z', h1, h2, h3⟩
      exact hno z' (lab_of_rel_r h2) ((satCEuc_iff _).mp hpre.1.1.2.1 v' (lab_of_rel_l h1)
        w (lab_of_rel_r h1) z' (lab_of_rel_r h2) i h1 h2) h3
    have hmem_next : (w, i) ∈ satPairs I
        ⟨insert (i, v, z) s.Λ.rel, s.Λ.ideal, insert (z, .var i.1) s.Λ.gamma⟩ := by
      simp only [satPairs, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hioa ▸ hw_ioa, Finset.mem_univ i⟩, v, z,
        Finset.mem_insert_of_mem hrel, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    have hlt : (satPairs I s.Λ).card <
        (satPairs I ⟨insert (i, v, z) s.Λ.rel, s.Λ.ideal, insert (z, .var i.1) s.Λ.gamma⟩).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨satPairs_mono hsub, fun heq ↦ hnot_mem (heq ▸ hmem_next)⟩)
    dsimp at hlt ⊢; omega
  | _ => dsimp; omega

private theorem ioaOpCount_unbounded :
    ∀ M : ℕ, ∃ t : ℕ, M ≤ (litProve_exec t).ioaOpCount := by
  by_contra h; push Not at h; rcases h with ⟨M, hM⟩
  rcases exists_stabilize_of_mono_bounded (fun t ↦ (litProve_exec t).ioaOpCount)
    (fun t ↦ litProve_exec_ioaOp_mono (Nat.le_succ t)) M (fun t ↦ Nat.le_of_lt (hM t))
    with ⟨t₁, ht₁⟩
  let I := (litProve_exec t₁).ioa
  have hioa_eq : ∀ t ≥ t₁, (litProve_exec t).ioa = I := fun t ht ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc]
      exact (litProveStep_ioa_eq_of_count_eq (litProve_exec_step (t₁ + m))
        ((ht₁ (t₁ + m + 1) (by omega)).trans (ht₁ (t₁ + m) (by omega)).symm)).trans (ih (by omega))
  have hbound : ∀ m : ℕ, (litProve_exec (t₁ + m)).stitlcCount - (litProve_exec t₁).stitlcCount ≤
      (satPairs I (litProve_exec (t₁ + m)).Λ).card := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc]; have hstep := litProve_exec_step (t₁ + m)
      have := litProveStep_satPairs_step (s := litProve_exec (t₁ + m))
        (litProveExecPack (t₁ + m)).2 (hioa_eq (t₁ + m) (by omega)) hstep
      have := litProveStep_stitlc_le hstep
      have := litProve_exec_stitlc_mono (a := t₁) (b := t₁ + m) (by omega)
      have := Finset.card_le_card (satPairs_mono (I := I) (litProveStep_subset hstep)); omega
  have hst_bdd : ∀ t : ℕ, (litProve_exec t).stitlcCount ≤
      (litProve_exec t₁).stitlcCount + 2 * I.card := fun t ↦ by
    by_cases ht : t ≤ t₁
    · exact (litProve_exec_stitlc_mono ht).trans (Nat.le_add_right _ _)
    · have hm : t₁ + (t - t₁) = t := by omega
      have hb := hbound (t - t₁); rw [hm] at hb
      have hcard : (satPairs I (litProve_exec t).Λ).card ≤ 2 * I.card := by
        classical
        have h1 : (satPairs I (litProve_exec t).Λ).card ≤
            (I ×ˢ (Finset.univ : Finset (Fin 2))).card :=
          Finset.card_le_card (by dsimp [satPairs]; exact Finset.filter_subset _ _)
        simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1; omega
      omega
  rcases stitlcCount_unbounded ((litProve_exec t₁).stitlcCount + 2 * I.card + 1) with ⟨t, ht⟩
  have := hst_bdd t; omega

/-- Refutation of literal `lem:termination-label-intro` (claims 4–5) and `thm:termination-prove`
(`proofsearch_new.tex:782-811`): along the priority-respecting execution `litProve_exec` of
literal `Prove_2^0` (`alg:ProveDSk-logical`) on `◇[0]p ∨ ◇[1]q`, the number of labels, the
number of `stitlc` applications, and the number of `IoaOp` applications all grow unboundedly. -/
theorem litProve_nonterminating :
    ∀ M : ℕ, ∃ t : ℕ,
      M ≤ (litProve_exec t).Λ.labels.card ∧
      M ≤ (litProve_exec t).stitlcCount ∧
      M ≤ (litProve_exec t).ioaOpCount := by
  intro M
  rcases stitlcCount_unbounded M with ⟨t₁, ht₁⟩
  rcases ioaOpCount_unbounded M with ⟨t₂, ht₂⟩
  refine ⟨max t₁ t₂, ?_, ?_, ?_⟩
  · exact (ht₁.trans (litProve_exec_stitlc_mono (le_max_left t₁ t₂))).trans
      (litProve_exec_stitlc_le_labels (max t₁ t₂))
  · exact ht₁.trans (litProve_exec_stitlc_mono (le_max_left t₁ t₂))
  · exact ht₂.trans (litProve_exec_ioaOp_mono (le_max_right t₁ t₂))

end

end Papers.arxiv_2402_03148
