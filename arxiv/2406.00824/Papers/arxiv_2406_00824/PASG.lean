module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Szekeres, Kristóf Marussy, István
   Majzik, "A Lazy Abstraction Algorithm for Markov Decision Processes: Theory and Initial
   Evaluation", arXiv:2406.00824, https://arxiv.org/abs/2406.00824. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00824.AbstractDomain

/-!
# Probabilistic Adaptive Simulation Graphs (PASGs) and Abstract Enabledness

This module formalizes Probabilistic Adaptive Simulation Graphs (Definition 2,
`main.tex:237-239`), the well-labeling constraints A1–D1 (Table 2, `main.tex:245-273`),
finished PASGs (`main.tex:284, 309`), the induced PASG MDP `T_PASG` (`main.tex:309`),
coverless trace representations (`main.tex:400`), Lemma 1 (`lm:abstract_enabledness`,
`main.tex:402-409`), and its covering-trace consequence (`main.tex:411`) under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2406_00824.PASG`: tuple `(N, E_T, E_C, L_c, L_a)` with initial node `n₀`.
* `Papers.arxiv_2406_00824.PASG.EdgeConsistent`: constraint B2 (1-to-1 assignment-to-node
  correspondence preserving probability, concrete label, and abstract overapproximation).
* `Papers.arxiv_2406_00824.PASG.WellLabeled`: constraints A1, A2, B1, B2, C1, C2, C3, D1.
* `Papers.arxiv_2406_00824.PASG.Finished`: every non-covered node is expanded for all
  enabled commands.
* `Papers.arxiv_2406_00824.PASGAction` and `PASG.toMDP`: induced MDP
  `(N, 𝒞 ∪ {cover}, T_PASG, n₀)`.
* `Papers.arxiv_2406_00824.PASG.coverless` and `PASG.reconstruct`: coverless trace
  representation and reconstruction.

## Main results

* `Papers.arxiv_2406_00824.PASG.reconstruct_coverless`: unique reconstruction of any
  valid PASG trace not ending in `cover` from its coverless representation (`main.tex:400`).
* `Papers.arxiv_2406_00824.PASG.abstract_enabledness`: Lemma 1 (`lm:abstract_enabledness`,
  `main.tex:402-409`).
* `Papers.arxiv_2406_00824.PASG.covered_trace_simulation`: covering consequence
  (`main.tex:411`).
-/

open scoped ENNReal

namespace Papers.arxiv_2406_00824

public section

/-- Actions of the MDP induced by a PASG (`main.tex:309`): either a symbolic command
`c ∈ 𝒞` or the `cover` action. -/
inductive PASGAction (Cmd : Type*) : Type _
  /-- Symbolic command action `c ∈ 𝒞` (enabled at non-covered nodes). -/
  | cmd (c : Cmd)
  /-- Covering transition `cover` (the unique action enabled at covered nodes). -/
  | cover
  deriving DecidableEq

/-- A Probabilistic Adaptive Simulation Graph `P = (N, E_T, E_C, L_c, L_a)` with initial node
`n₀` (Definition 2, `main.tex:237-239`, `284`, `309`). -/
structure PASG {V : Type*} {R : V → Type*} {BExpr : Type*} {Expr : V → Type*} {Cmd : Type*}
    {Abs : Type*} [PartialOrder Abs] [BoundedOrder Abs]
    (M : SymbolicMDP V R BExpr Expr Cmd)
    (D : AbstractDomain (SymbolicMDP.Val V R) Abs)
    (N : Type*) where
  /-- Set of nodes currently belonging to the PASG. -/
  nodes : Set N
  /-- Initial node `n₀`. -/
  init : N
  /-- Transition edges `E_T ⊆ N × 𝒞 × 𝔻(N)`. -/
  transEdges : Set (N × Cmd × PMF N)
  /-- Directed covering edges `E_C ⊆ N × N`. -/
  coverEdges : Set (N × N)
  /-- Concrete labeling function `L_c : N → VAL_𝒱`. -/
  concreteLabel : N → SymbolicMDP.Val V R
  /-- Abstract labeling function `L_a : N → Ŝ`. -/
  abstractLabel : N → Abs

namespace PASG

variable {V : Type*} {R : V → Type*} {BExpr : Type*} {Expr : V → Type*} {Cmd : Type*}
variable {Abs : Type*} [PartialOrder Abs] [BoundedOrder Abs]
variable {M : SymbolicMDP V R BExpr Expr Cmd}
variable {D : AbstractDomain (SymbolicMDP.Val V R) Abs}
variable {N : Type*}

/-- A node `n` is covered iff there is an outgoing covering edge `(n, n') ∈ E_C`. -/
def IsCovered (P : PASG M D N) (n : N) : Prop :=
  ∃ n', (n, n') ∈ P.coverEdges

theorem isCovered_iff (P : PASG M D N) (n : N) :
    P.IsCovered n ↔ ∃ n', (n, n') ∈ P.coverEdges := by
  rfl

/-- Constraint B2 (Table 2, `main.tex:258-259`): for a transition edge `e = (n, c, d) ∈ E_T`,
there is a 1-to-1 correspondence `f : Supp(d_c) ≃ Supp(d)` matching probabilities,
concrete labels, and abstract post overapproximation. -/
def EdgeConsistent (P : PASG M D N) (n : N) (c : Cmd) (d : PMF N) : Prop :=
  ∃ f : { a // a ∈ (M.cmdDist c).support } ≃ { m // m ∈ d.support },
    ∀ a,
      d (f a).1 = M.cmdDist c a.1 ∧
      (f a).1 ∈ P.nodes ∧
      P.concreteLabel (f a).1 = M.evalAssign a.1 (P.concreteLabel n) ∧
      D.evalAssignAbs M a.1 (P.abstractLabel n) ≤ P.abstractLabel (f a).1

theorem edgeConsistent_iff (P : PASG M D N) (n : N) (c : Cmd) (d : PMF N) :
    P.EdgeConsistent n c d ↔
      ∃ f : { a // a ∈ (M.cmdDist c).support } ≃ { m // m ∈ d.support },
        ∀ a,
          d (f a).1 = M.cmdDist c a.1 ∧
          (f a).1 ∈ P.nodes ∧
          P.concreteLabel (f a).1 = M.evalAssign a.1 (P.concreteLabel n) ∧
          D.evalAssignAbs M a.1 (P.abstractLabel n) ≤ P.abstractLabel (f a).1 := by
  rfl

/-- Well-labeling constraints A1–D1 of a PASG (Table 2, `main.tex:245-273`) together with
graph-membership and edge-functionality invariants (`main.tex:284, 309`). -/
structure WellLabeled (P : PASG M D N) : Prop where
  /-- Initial node belongs to `P.nodes`. -/
  init_mem : P.init ∈ P.nodes
  /-- Initial node carries the initial concrete valuation `L_c(n₀) = val₀`. -/
  init_concrete : P.concreteLabel P.init = M.initVal
  /-- Transition edge sources belong to `P.nodes`. -/
  trans_src_mem : ∀ {n c d}, (n, c, d) ∈ P.transEdges → n ∈ P.nodes
  /-- At most one transition edge per `(n, c)` pair (`main.tex:309`). -/
  trans_functional : ∀ {n c d₁ d₂},
    (n, c, d₁) ∈ P.transEdges → (n, c, d₂) ∈ P.transEdges → d₁ = d₂
  /-- Covering edge endpoints belong to `P.nodes`. -/
  cover_mem : ∀ {n n'}, (n, n') ∈ P.coverEdges → n ∈ P.nodes ∧ n' ∈ P.nodes
  /-- Every covered node has a unique covering node (`main.tex:309`). -/
  cover_functional : ∀ {n n₁ n₂},
    (n, n₁) ∈ P.coverEdges → (n, n₂) ∈ P.coverEdges → n₁ = n₂
  /-- **A1)**: Abstract label contains concrete label (`∀ n ∈ N, L_c(n) ∈ γ(L_a(n))`). -/
  a1 : ∀ n ∈ P.nodes, P.concreteLabel n ∈ D.gamma (P.abstractLabel n)
  /-- **A2)**: Concrete label exactly represents the abstract label w.r.t. enabled commands. -/
  a2 : ∀ n ∈ P.nodes, ∀ c : Cmd,
    D.evalBExprAbs M (M.cmdGuard c) (P.abstractLabel n) =
      ThreeVal.ofBool (M.evalBExpr (M.cmdGuard c) (P.concreteLabel n))
  /-- **B1)**: Transition edge command is enabled in the source concrete label. -/
  b1 : ∀ {n c d}, (n, c, d) ∈ P.transEdges → M.CmdEnabled (P.concreteLabel n) c
  /-- **B2)**: Result nodes match command assignments in probability, `L_c`, and `L_a`. -/
  b2 : ∀ {n c d}, (n, c, d) ∈ P.transEdges → P.EdgeConsistent n c d
  /-- **C1)**: Abstract label of covering node contains concrete label of covered node. -/
  c1 : ∀ {n n'}, (n, n') ∈ P.coverEdges → P.concreteLabel n ∈ D.gamma (P.abstractLabel n')
  /-- **C2)**: Covering node is at least as abstract as covered node (`L_a(n) ≤ L_a(n')`). -/
  c2 : ∀ {n n'}, (n, n') ∈ P.coverEdges → P.abstractLabel n ≤ P.abstractLabel n'
  /-- **C3)**: Covering node is not itself covered. -/
  c3 : ∀ {n n'}, (n, n') ∈ P.coverEdges → ¬ P.IsCovered n'
  /-- **D1)**: At most one non-covered node carries any given concrete valuation. -/
  d1 : ∀ n ∈ P.nodes, ∀ n' ∈ P.nodes,
    n ≠ n' → P.concreteLabel n = P.concreteLabel n' → P.IsCovered n ∨ P.IsCovered n'

/-- A PASG is *finished* (`main.tex:284, 289, 309`) if every non-covered node has an outgoing
transition edge for every command enabled in its concrete label. -/
def Finished (P : PASG M D N) : Prop :=
  ∀ n ∈ P.nodes, ¬ P.IsCovered n → ∀ c : Cmd,
    M.CmdEnabled (P.concreteLabel n) c → ∃ d : PMF N, (n, c, d) ∈ P.transEdges

theorem finished_iff (P : PASG M D N) :
    P.Finished ↔
      ∀ n ∈ P.nodes, ¬ P.IsCovered n → ∀ c : Cmd,
        M.CmdEnabled (P.concreteLabel n) c → ∃ d : PMF N, (n, c, d) ∈ P.transEdges := by
  rfl

/-- Target nodes of a PASG w.r.t. target formula `φ` (`main.tex:231`): nodes whose concrete
label satisfies `φ` (equivalently, where the target command `(φ, δ_id)` is enabled). -/
def targetNodes (P : PASG M D N) (φ : BExpr) : Set N :=
  { n | n ∈ P.nodes ∧ M.evalBExpr φ (P.concreteLabel n) = true }

theorem mem_targetNodes_iff (P : PASG M D N) (φ : BExpr) (n : N) :
    n ∈ P.targetNodes φ ↔ n ∈ P.nodes ∧ M.evalBExpr φ (P.concreteLabel n) = true :=
  Iff.rfl

/-- The MDP `(N, 𝒞 ∪ {cover}, T_PASG, n₀)` induced by a PASG (`main.tex:309`). -/
noncomputable def toMDP (P : PASG M D N) : MDP N (PASGAction Cmd) where
  trans n act m := by
    classical
    exact if n ∈ P.nodes then
      if hcov : P.IsCovered n then
        match act with
        | PASGAction.cover => PMF.pure hcov.choose m
        | PASGAction.cmd _ => 0
      else
        match act with
        | PASGAction.cover => 0
        | PASGAction.cmd c =>
          if he : ∃ d : PMF N, (n, c, d) ∈ P.transEdges then he.choose m else 0
    else 0
  sum_eq_zero_or_one n act := by
    classical
    by_cases hn : n ∈ P.nodes
    · simp only [hn, ↓reduceIte]
      by_cases hcov : P.IsCovered n
      · simp only [hcov, ↓reduceDIte]
        cases act with
        | cover => right; exact (PMF.pure hcov.choose).tsum_coe
        | cmd c => left; simp
      · simp only [hcov, ↓reduceDIte]
        cases act with
        | cover => left; simp
        | cmd c =>
          by_cases he : ∃ d : PMF N, (n, c, d) ∈ P.transEdges
          · right
            simp only [he, ↓reduceDIte]
            exact he.choose.tsum_coe
          · left
            simp [he]
    · left
      simp [hn]
  init := P.init

@[simp]
theorem toMDP_init (P : PASG M D N) : P.toMDP.init = P.init := by
  rfl

/-- Resolve a node through its unique covering edge if covered, or return itself otherwise. -/
noncomputable def resolveCover (P : PASG M D N) (n : N) : N := by
  classical
  exact if hcov : P.IsCovered n then hcov.choose else n

theorem resolveCover_of_mem {P : PASG M D N} (hwl : P.WellLabeled) {n n' : N}
    (hcov : (n, n') ∈ P.coverEdges) : P.resolveCover n = n' := by
  classical
  have hex : P.IsCovered n := ⟨n', hcov⟩
  unfold resolveCover
  simp only [hex, ↓reduceDIte]
  exact hwl.cover_functional hex.choose_spec hcov

theorem resolveCover_of_not_covered {P : PASG M D N} {n : N} (hnc : ¬ P.IsCovered n) :
    P.resolveCover n = n := by
  classical
  unfold resolveCover
  simp [hnc]

theorem resolveCover_mem {P : PASG M D N} (hwl : P.WellLabeled) {n : N} (hn : n ∈ P.nodes) :
    P.resolveCover n ∈ P.nodes := by
  classical
  by_cases hcov : P.IsCovered n
  · rcases hcov with ⟨n', hn'⟩
    rw [P.resolveCover_of_mem hwl hn']
    exact (hwl.cover_mem hn').2
  · rw [P.resolveCover_of_not_covered hcov]
    exact hn

theorem not_isCovered_resolveCover {P : PASG M D N} (hwl : P.WellLabeled) (n : N) :
    ¬ P.IsCovered (P.resolveCover n) := by
  classical
  by_cases hcov : P.IsCovered n
  · rcases hcov with ⟨n', hn'⟩
    rw [P.resolveCover_of_mem hwl hn']
    exact hwl.c3 hn'
  · rw [P.resolveCover_of_not_covered hcov]
    exact hcov

theorem abstractLabel_le_resolveCover {P : PASG M D N} (hwl : P.WellLabeled) (n : N) :
    P.abstractLabel n ≤ P.abstractLabel (P.resolveCover n) := by
  classical
  by_cases hcov : P.IsCovered n
  · rcases hcov with ⟨n', hn'⟩
    rw [P.resolveCover_of_mem hwl hn']
    exact hwl.c2 hn'
  · rw [P.resolveCover_of_not_covered hcov]

theorem toMDP_trans_cover_of_mem {P : PASG M D N} (hwl : P.WellLabeled) {n n' : N}
    (hcov : (n, n') ∈ P.coverEdges) (m : N) :
    P.toMDP.trans n PASGAction.cover m = PMF.pure n' m := by
  classical
  have hn : n ∈ P.nodes := (hwl.cover_mem hcov).1
  have hex : P.IsCovered n := ⟨n', hcov⟩
  dsimp only [toMDP]
  simp only [hn, ↓reduceIte, hex, ↓reduceDIte]
  rw [hwl.cover_functional hex.choose_spec hcov]

theorem toMDP_trans_cmd_of_covered {P : PASG M D N} {n : N} (hcov : P.IsCovered n)
    (c : Cmd) (m : N) :
    P.toMDP.trans n (PASGAction.cmd c) m = 0 := by
  classical
  dsimp only [toMDP]
  by_cases hn : n ∈ P.nodes
  · simp [hn, hcov]
  · simp [hn]

theorem toMDP_trans_cover_of_not_covered {P : PASG M D N} {n : N} (hnc : ¬ P.IsCovered n)
    (m : N) :
    P.toMDP.trans n PASGAction.cover m = 0 := by
  classical
  dsimp only [toMDP]
  by_cases hn : n ∈ P.nodes
  · simp [hn, hnc]
  · simp [hn]

theorem toMDP_trans_cmd_of_mem {P : PASG M D N} (hwl : P.WellLabeled) {n : N} {c : Cmd}
    {d : PMF N} (hnc : ¬ P.IsCovered n) (he : (n, c, d) ∈ P.transEdges) (m : N) :
    P.toMDP.trans n (PASGAction.cmd c) m = d m := by
  classical
  have hn : n ∈ P.nodes := hwl.trans_src_mem he
  have hex : ∃ d' : PMF N, (n, c, d') ∈ P.transEdges := ⟨d, he⟩
  dsimp only [toMDP]
  simp only [hn, ↓reduceIte, hnc, ↓reduceDIte, hex]
  rw [hwl.trans_functional hex.choose_spec he]

theorem toMDP_enabled_cover_iff {P : PASG M D N} (hwl : P.WellLabeled) (n : N) :
    P.toMDP.Enabled n PASGAction.cover ↔ P.IsCovered n := by
  constructor
  · intro hen
    by_contra hnc
    have hsum : (∑' m, P.toMDP.trans n PASGAction.cover m) = 0 := by
      simp [P.toMDP_trans_cover_of_not_covered hnc]
    rw [MDP.enabled_iff, hsum] at hen
    exact zero_ne_one hen
  · rintro ⟨n', hcov⟩
    rw [MDP.enabled_iff]
    simp only [P.toMDP_trans_cover_of_mem hwl hcov]
    exact (PMF.pure n').tsum_coe

theorem toMDP_enabled_cmd_iff {P : PASG M D N} (hwl : P.WellLabeled) (n : N) (c : Cmd) :
    P.toMDP.Enabled n (PASGAction.cmd c) ↔
      ¬ P.IsCovered n ∧ ∃ d : PMF N, (n, c, d) ∈ P.transEdges := by
  classical
  constructor
  · intro hen
    by_cases hcov : P.IsCovered n
    · exfalso
      have hsum : (∑' m, P.toMDP.trans n (PASGAction.cmd c) m) = 0 := by
        simp [P.toMDP_trans_cmd_of_covered hcov]
      rw [MDP.enabled_iff, hsum] at hen
      exact zero_ne_one hen
    · refine ⟨hcov, ?_⟩
      by_contra hne
      have hzero : ∀ m, P.toMDP.trans n (PASGAction.cmd c) m = 0 := by
        intro m
        dsimp only [toMDP]
        by_cases hn : n ∈ P.nodes
        · simp [hn, hcov, hne]
        · simp [hn]
      have hsum : (∑' m, P.toMDP.trans n (PASGAction.cmd c) m) = 0 := by simp [hzero]
      rw [MDP.enabled_iff, hsum] at hen
      exact zero_ne_one hen
  · rintro ⟨hnc, d, he⟩
    rw [MDP.enabled_iff]
    simp only [P.toMDP_trans_cmd_of_mem hwl hnc he]
    exact d.tsum_coe

theorem cmdEnabled_iff_of_mem_gamma {P : PASG M D N} (hwl : P.WellLabeled) {n : N}
    (hn : n ∈ P.nodes) {s : SymbolicMDP.Val V R} (hs : s ∈ D.gamma (P.abstractLabel n))
    (c : Cmd) :
    M.CmdEnabled s c ↔ M.CmdEnabled (P.concreteLabel n) c := by
  have ha2 := hwl.a2 n hn c
  have hall := (D.evalBExprAbs_eq_ofBool_iff M (hwl.a1 n hn)).mp ha2 s hs
  rw [M.cmdEnabled_iff, M.cmdEnabled_iff, hall]

theorem evalBExpr_eq_of_mem_gamma_of_cmd {P : PASG M D N} (hwl : P.WellLabeled) {n : N}
    (hn : n ∈ P.nodes) {s : SymbolicMDP.Val V R} (hs : s ∈ D.gamma (P.abstractLabel n))
    {b : BExpr} (hb : ∃ c : Cmd, M.cmdGuard c = b) :
    M.evalBExpr b s = M.evalBExpr b (P.concreteLabel n) := by
  rcases hb with ⟨c, rfl⟩
  exact (D.evalBExprAbs_eq_ofBool_iff M (hwl.a1 n hn)).mp (hwl.a2 n hn c) s hs

/-- Coverless representation of a PASG trace (`main.tex:400`): drops every step whose
action is `PASGAction.cover`. -/
def coverless (h : History N (PASGAction Cmd)) : History N Cmd :=
  ⟨h.head, h.steps.filterMap fun p =>
    match p.1 with
    | PASGAction.cover => none
    | PASGAction.cmd c => some (c, p.2)⟩

/-- Predicate expressing that a PASG trace does not end with a `cover` action (`main.tex:400`). -/
def EndsNotCover (h : History N (PASGAction Cmd)) : Prop :=
  ∀ p, h.steps.getLast? = some p → p.1 ≠ PASGAction.cover

theorem coverless_init (n : N) :
    coverless (Cmd := Cmd) (History.init n) = History.init n := by
  rfl

theorem coverless_snoc_cmd (h : History N (PASGAction Cmd)) (c : Cmd) (m : N) :
    coverless (h.snoc (PASGAction.cmd c) m) = (coverless h).snoc c m := by
  ext <;> simp [coverless, List.filterMap_append]

theorem coverless_snoc_cover (h : History N (PASGAction Cmd)) (m : N) :
    coverless (h.snoc PASGAction.cover m) = coverless h := by
  ext <;> simp [coverless, List.filterMap_append]

theorem endsNotCover_init (n : N) : EndsNotCover (Cmd := Cmd) (History.init n) := by
  intro p hp
  simp at hp

theorem endsNotCover_snoc_cmd (h : History N (PASGAction Cmd)) (c : Cmd) (m : N) :
    EndsNotCover (h.snoc (PASGAction.cmd c) m) := by
  intro p hp
  simp only [History.steps_snoc, List.getLast?_concat, Option.some.injEq] at hp
  subst hp
  intro hEq
  cases hEq

/-- Reconstruct a PASG trace from its coverless representation by inserting the unique
`cover` transition whenever a command step leaves a covered node (`main.tex:400`). -/
noncomputable def reconstructSteps (P : PASG M D N) :
    N → List (Cmd × N) → List (PASGAction Cmd × N)
  | _, [] => []
  | cur, (c, m) :: rest => by
    classical
    exact if hcov : P.IsCovered cur then
      (PASGAction.cover, hcov.choose) :: (PASGAction.cmd c, m) :: P.reconstructSteps m rest
    else
      (PASGAction.cmd c, m) :: P.reconstructSteps m rest

/-- Reconstruct a full PASG history from its coverless representation (`main.tex:400`). -/
noncomputable def reconstruct (P : PASG M D N) (h : History N Cmd) :
    History N (PASGAction Cmd) :=
  ⟨h.head, P.reconstructSteps h.head h.steps⟩

private theorem filterMap_reconstructSteps (P : PASG M D N) :
    ∀ (cur : N) (l : List (Cmd × N)),
      ((P.reconstructSteps cur l).filterMap fun p =>
        match p.1 with
        | PASGAction.cover => none
        | PASGAction.cmd c => some (c, p.2)) = l
  | _, [] => rfl
  | cur, (c, m) :: rest => by
    classical
    unfold reconstructSteps
    by_cases hcov : P.IsCovered cur
    · simp only [hcov, ↓reduceDIte, List.filterMap_cons]
      exact congrArg ((c, m) :: ·) (filterMap_reconstructSteps P m rest)
    · simp only [hcov, ↓reduceDIte, List.filterMap_cons]
      exact congrArg ((c, m) :: ·) (filterMap_reconstructSteps P m rest)

/-- Taking the coverless representation of a reconstructed trace recovers the coverless
trace (`main.tex:400`). -/
theorem coverless_reconstruct (P : PASG M D N) (h : History N Cmd) :
    coverless (P.reconstruct h) = h := by
  rcases h with ⟨hd, steps⟩
  simp [coverless, reconstruct, filterMap_reconstructSteps]

private theorem reconstructSteps_filterMap_of_valid {P : PASG M D N} (hwl : P.WellLabeled) :
    ∀ (cur : N) (l : List (PASGAction Cmd × N)),
      P.toMDP.IsValidFrom cur l →
      (∀ p, l.getLast? = some p → p.1 ≠ PASGAction.cover) →
      P.reconstructSteps cur (l.filterMap fun p =>
        match p.1 with
        | PASGAction.cover => none
        | PASGAction.cmd c => some (c, p.2)) = l
  | _, [], _, _ => rfl
  | cur, (PASGAction.cmd c, m) :: rest, hval, hlast => by
    classical
    rcases (MDP.isValidFrom_cons_iff.mp hval) with ⟨hpos, hrest⟩
    have hen : P.toMDP.Enabled cur (PASGAction.cmd c) := P.toMDP.enabled_of_trans_pos hpos
    have hnc : ¬ P.IsCovered cur := ((P.toMDP_enabled_cmd_iff hwl cur c).mp hen).1
    have hlast' : ∀ p, rest.getLast? = some p → p.1 ≠ PASGAction.cover := by
      intro p hp
      apply hlast p
      cases rest with
      | nil => simp at hp
      | cons q qs => simpa using hp
    simp only [List.filterMap_cons]
    unfold reconstructSteps
    simp only [hnc, ↓reduceDIte]
    exact congrArg ((PASGAction.cmd c, m) :: ·)
      (reconstructSteps_filterMap_of_valid hwl m rest hrest hlast')
  | cur, (PASGAction.cover, n') :: rest, hval, hlast => by
    classical
    rcases (MDP.isValidFrom_cons_iff.mp hval) with ⟨hpos, hrest⟩
    have hen : P.toMDP.Enabled cur PASGAction.cover := P.toMDP.enabled_of_trans_pos hpos
    have hcov : P.IsCovered cur := (P.toMDP_enabled_cover_iff hwl cur).mp hen
    have hn'_eq : n' = hcov.choose := by
      have htrans := P.toMDP_trans_cover_of_mem hwl hcov.choose_spec n'
      rw [htrans] at hpos
      by_contra hne
      rw [PMF.pure_apply_of_ne _ _ hne] at hpos
      exact (lt_irrefl 0) hpos
    subst hn'_eq
    cases rest with
    | nil =>
      exact False.elim (hlast (PASGAction.cover, hcov.choose) (by simp) rfl)
    | cons q qs =>
      rcases q with ⟨act₂, m⟩
      rcases (MDP.isValidFrom_cons_iff.mp hrest) with ⟨hpos₂, hrest₂⟩
      have hnc' : ¬ P.IsCovered hcov.choose := hwl.c3 hcov.choose_spec
      cases act₂ with
      | cover =>
        have hen₂ := P.toMDP.enabled_of_trans_pos hpos₂
        exact False.elim (hnc' ((P.toMDP_enabled_cover_iff hwl hcov.choose).mp hen₂))
      | cmd c =>
        have hlast₂ : ∀ p, qs.getLast? = some p → p.1 ≠ PASGAction.cover := by
          intro p hp
          apply hlast p
          cases qs with
          | nil => simp at hp
          | cons r rs => simpa using hp
        simp only [List.filterMap_cons]
        unfold reconstructSteps
        simp only [hcov, ↓reduceDIte]
        exact congrArg
          (fun tail => (PASGAction.cover, hcov.choose) :: (PASGAction.cmd c, m) :: tail)
          (reconstructSteps_filterMap_of_valid hwl m qs hrest₂ hlast₂)

/-- Unique reconstruction of any valid PASG trace not ending in `cover` from its coverless
representation (`main.tex:400`). -/
theorem reconstruct_coverless {P : PASG M D N} (hwl : P.WellLabeled)
    {τ : History N (PASGAction Cmd)} (htr : P.toMDP.IsTrace τ) (hnc : EndsNotCover τ) :
    P.reconstruct (coverless τ) = τ := by
  rcases τ with ⟨hd, steps⟩
  simp only [reconstruct, coverless]
  congr 1
  exact reconstructSteps_filterMap_of_valid hwl hd steps ((P.toMDP.isTrace_iff _).mp htr).2 hnc

/-- Helper: single step of abstract enabledness from a PASG node `n` containing concrete
state `s ∈ γ(L_a(n))`. -/
theorem step_of_mem_gamma {P : PASG M D N} (hwl : P.WellLabeled) (hfin : P.Finished)
    {n : N} (hn : n ∈ P.nodes) {s : SymbolicMDP.Val V R} (hs : s ∈ D.gamma (P.abstractLabel n))
    {c : Cmd} (hc : M.CmdEnabled s c) {a : SymbolicMDP.Assignment V Expr}
    (ha : a ∈ (M.cmdDist c).support) :
    ∃ (d : PMF N) (m : N),
      (P.resolveCover n, c, d) ∈ P.transEdges ∧
      0 < d m ∧
      m ∈ P.nodes ∧
      M.evalAssign a s ∈ D.gamma (P.abstractLabel m) := by
  set n' := P.resolveCover n
  have hn' : n' ∈ P.nodes := P.resolveCover_mem hwl hn
  have hnc' : ¬ P.IsCovered n' := P.not_isCovered_resolveCover hwl n
  have hs' : s ∈ D.gamma (P.abstractLabel n') :=
    D.mem_gamma_of_le (P.abstractLabel_le_resolveCover hwl n) hs
  have hc' : M.CmdEnabled (P.concreteLabel n') c :=
    (P.cmdEnabled_iff_of_mem_gamma hwl hn' hs' c).mp hc
  obtain ⟨d, hed⟩ := hfin n' hn' hnc' c hc'
  obtain ⟨f, hf⟩ := hwl.b2 hed
  let m := (f ⟨a, ha⟩).1
  have hm_supp : m ∈ d.support := (f ⟨a, ha⟩).2
  have hpos : 0 < d m := pos_iff_ne_zero.mpr ((PMF.mem_support_iff d m).mp hm_supp)
  obtain ⟨_, hm_mem, _, hle_abs⟩ := hf ⟨a, ha⟩
  have hmem_abs : M.evalAssign a s ∈ D.gamma (P.abstractLabel m) :=
    D.mem_gamma_of_le hle_abs (D.mem_gamma_evalAssignAbs M hs')
  exact ⟨d, m, hed, hpos, hm_mem, hmem_abs⟩

/-- **Lemma 1 (`lm:abstract_enabledness`, `main.tex:402-409`)**:
For any well-labeled finished PASG `P` of `M`, every concrete trace
`s₀ --c₁--> s₁ --...--> sₖ` of `M` admits a valid PASG trace `τHat` not ending in `cover`
whose coverless representation `n₀ --c₁--> n₁ --...--> nₖ` has the exact same commands
and satisfies `sᵢ ∈ γ(L_a(nᵢ))` for all `i = 0..k`. -/
theorem abstract_enabledness {P : PASG M D N} (hwl : P.WellLabeled) (hfin : P.Finished)
    {τ : History (SymbolicMDP.Val V R) Cmd} (hτ : M.toMDP.IsTrace τ) :
    ∃ τHat : History N (PASGAction Cmd),
      P.toMDP.IsTrace τHat ∧
      EndsNotCover τHat ∧
      (coverless τHat).steps.map Prod.fst = τ.steps.map Prod.fst ∧
      τ.head ∈ D.gamma (P.abstractLabel (coverless τHat).head) ∧
      (∀ (i : ℕ) (hi₁ : i < τ.steps.length) (hi₂ : i < (coverless τHat).steps.length),
        (τ.steps[i]'hi₁).2 ∈ D.gamma (P.abstractLabel ((coverless τHat).steps[i]'hi₂).2)) ∧
      τ.last ∈ D.gamma (P.abstractLabel τHat.last) ∧
      τHat.last ∈ P.nodes := by
  rcases τ with ⟨s₀, steps⟩
  rcases (M.toMDP.isTrace_iff _).mp hτ with ⟨hs₀, hvalid⟩
  clear hτ
  dsimp only at hs₀ hvalid
  rw [SymbolicMDP.toMDP_init] at hs₀
  subst hs₀
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨History.init P.init, P.toMDP.isTrace_init, endsNotCover_init P.init, rfl, ?_, ?_, ?_,
      by simpa using hwl.init_mem⟩
    · rw [coverless_init]
      simpa [hwl.init_concrete] using hwl.a1 P.init hwl.init_mem
    · intro i hi₁; simp at hi₁
    · simpa [hwl.init_concrete] using hwl.a1 P.init hwl.init_mem
  | append_singleton pref step ih =>
    rcases step with ⟨c, s'⟩
    have hsnoc : M.toMDP.IsTrace ((History.mk M.initVal pref).snoc c s') :=
      (M.toMDP.isTrace_iff _).mpr ⟨by simp, by simpa using hvalid⟩
    rw [MDP.isTrace_snoc_iff] at hsnoc
    rcases hsnoc with ⟨hpref_tr, hpos_step⟩
    obtain ⟨τHat, htr_hat, hnc_hat, hcmds_hat, hhead_hat, hall_hat, hlast_hat, hmem_hat⟩ :=
      ih ((M.toMDP.isTrace_iff _).mp hpref_tr).2
    have ⟨hc_en, a, ha_supp, ha_eval⟩ :=
      (M.toMDP_trans_pos_iff (History.mk M.initVal pref).last c s').mp hpos_step
    obtain ⟨d, m, hed, hpos_d, hm_mem, hm_abs⟩ :=
      P.step_of_mem_gamma hwl hfin hmem_hat hlast_hat hc_en ha_supp
    rw [ha_eval] at hm_abs
    have hnc_res : ¬ P.IsCovered (P.resolveCover τHat.last) :=
      P.not_isCovered_resolveCover hwl τHat.last
    have hpos_cmd : 0 < P.toMDP.trans (P.resolveCover τHat.last) (PASGAction.cmd c) m := by
      rwa [P.toMDP_trans_cmd_of_mem hwl hnc_res hed m]
    have hlast_eq : (History.mk M.initVal (pref ++ [(c, s')])).last = s' :=
      History.last_snoc ⟨M.initVal, pref⟩ c s'
    have hfinish : ∀ τHat' : History N (PASGAction Cmd),
        P.toMDP.IsTrace τHat' →
        EndsNotCover τHat' →
        coverless τHat' = (coverless τHat).snoc c m →
        τHat'.last = m →
        ∃ τHat' : History N (PASGAction Cmd),
          P.toMDP.IsTrace τHat' ∧
          EndsNotCover τHat' ∧
          (coverless τHat').steps.map Prod.fst = (pref ++ [(c, s')]).map Prod.fst ∧
          M.initVal ∈ D.gamma (P.abstractLabel (coverless τHat').head) ∧
          (∀ (i : ℕ) (hi₁ : i < (pref ++ [(c, s')]).length)
              (hi₂ : i < (coverless τHat').steps.length),
            ((pref ++ [(c, s')])[i]'hi₁).2 ∈
              D.gamma (P.abstractLabel ((coverless τHat').steps[i]'hi₂).2)) ∧
          (History.mk M.initVal (pref ++ [(c, s')])).last ∈ D.gamma (P.abstractLabel τHat'.last) ∧
          τHat'.last ∈ P.nodes := by
      intro τHat' htr' hnc' hcl' hlast'
      refine ⟨τHat', htr', hnc', ?_, ?_, ?_, ?_, by rw [hlast']; exact hm_mem⟩
      · simp [hcl', hcmds_hat]
      · simpa [hcl'] using hhead_hat
      · intro i hi₁ hi₂
        have hlen_cl : (coverless τHat).steps.length = pref.length := by
          have := congrArg List.length hcmds_hat
          simpa using this
        have hi₂' : i < ((coverless τHat).snoc c m).steps.length := by simpa [hcl'] using hi₂
        have hget : ((coverless τHat').steps[i]'hi₂) =
            (((coverless τHat).snoc c m).steps[i]'hi₂') := by
          simp only [hcl']
        rw [hget]
        by_cases hlt : i < pref.length
        · have hlt₂ : i < (coverless τHat).steps.length := by omega
          simpa [List.getElem_append_left hlt, List.getElem_append_left hlt₂] using
            hall_hat i hlt hlt₂
        · have heq : i = pref.length := by
            simp only [List.length_append, List.length_singleton] at hi₁
            omega
          subst heq
          simpa [hlen_cl] using hm_abs
      · rw [hlast_eq, hlast']
        exact hm_abs
    by_cases hcov : P.IsCovered τHat.last
    · rcases hcov with ⟨n', hn'⟩
      have hres_eq : P.resolveCover τHat.last = n' := P.resolveCover_of_mem hwl hn'
      let τHat' := (τHat.snoc PASGAction.cover n').snoc (PASGAction.cmd c) m
      have htr_cov : P.toMDP.IsTrace (τHat.snoc PASGAction.cover n') := by
        rw [MDP.isTrace_snoc_iff]
        refine ⟨htr_hat, ?_⟩
        rw [P.toMDP_trans_cover_of_mem hwl hn' n', PMF.pure_apply_self]
        exact zero_lt_one
      have htr' : P.toMDP.IsTrace τHat' := by
        rw [MDP.isTrace_snoc_iff]
        refine ⟨htr_cov, ?_⟩
        simpa [History.last_snoc, hres_eq] using hpos_cmd
      exact hfinish τHat' htr' (endsNotCover_snoc_cmd _ c m)
        (by simp [τHat', coverless_snoc_cmd, coverless_snoc_cover])
        (History.last_snoc _ _ _)
    · have hres_eq : P.resolveCover τHat.last = τHat.last := P.resolveCover_of_not_covered hcov
      let τHat' := τHat.snoc (PASGAction.cmd c) m
      have htr' : P.toMDP.IsTrace τHat' := by
        rw [MDP.isTrace_snoc_iff]
        refine ⟨htr_hat, ?_⟩
        simpa [hres_eq] using hpos_cmd
      exact hfinish τHat' htr' (endsNotCover_snoc_cmd _ c m)
        (by simp [τHat', coverless_snoc_cmd])
        (History.last_snoc _ _ _)

/-- Validity of a sequence of `(command, assignment)` pairs executed from concrete state `s`. -/
def ValidCmdAssignSeq (M : SymbolicMDP V R BExpr Expr Cmd) :
    SymbolicMDP.Val V R → List (Cmd × SymbolicMDP.Assignment V Expr) → Prop
  | _, [] => True
  | s, (c, a) :: rest =>
    M.CmdEnabled s c ∧ a ∈ (M.cmdDist c).support ∧
      ValidCmdAssignSeq M (M.evalAssign a s) rest

private theorem validCmdAssignSeq_of_same_abstract {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) :
    ∀ (seq : List (Cmd × SymbolicMDP.Assignment V Expr)) (m : N)
      (s t : SymbolicMDP.Val V R),
      m ∈ P.nodes →
      s ∈ D.gamma (P.abstractLabel m) →
      t ∈ D.gamma (P.abstractLabel m) →
      ValidCmdAssignSeq M s seq →
      ValidCmdAssignSeq M t seq
  | [], _, _, _, _, _, _, _ => trivial
  | (c, a) :: rest, m, s, t, hm, hs, ht, ⟨hc_s, ha_supp, hrest_s⟩ => by
    set m' := P.resolveCover m
    have hm' : m' ∈ P.nodes := P.resolveCover_mem hwl hm
    have hnc' : ¬ P.IsCovered m' := P.not_isCovered_resolveCover hwl m
    have hs' : s ∈ D.gamma (P.abstractLabel m') :=
      D.mem_gamma_of_le (P.abstractLabel_le_resolveCover hwl m) hs
    have ht' : t ∈ D.gamma (P.abstractLabel m') :=
      D.mem_gamma_of_le (P.abstractLabel_le_resolveCover hwl m) ht
    have hc_m' : M.CmdEnabled (P.concreteLabel m') c :=
      (P.cmdEnabled_iff_of_mem_gamma hwl hm' hs' c).mp hc_s
    have hc_t : M.CmdEnabled t c :=
      (P.cmdEnabled_iff_of_mem_gamma hwl hm' ht' c).mpr hc_m'
    obtain ⟨d, hed⟩ := hfin m' hm' hnc' c hc_m'
    obtain ⟨f, hf⟩ := hwl.b2 hed
    obtain ⟨_, hm_next_mem, _, hle_abs⟩ := hf ⟨a, ha_supp⟩
    have hs_next : M.evalAssign a s ∈ D.gamma (P.abstractLabel (f ⟨a, ha_supp⟩).1) :=
      D.mem_gamma_of_le hle_abs (D.mem_gamma_evalAssignAbs M hs')
    have ht_next : M.evalAssign a t ∈ D.gamma (P.abstractLabel (f ⟨a, ha_supp⟩).1) :=
      D.mem_gamma_of_le hle_abs (D.mem_gamma_evalAssignAbs M ht')
    exact ⟨hc_t, ha_supp, validCmdAssignSeq_of_same_abstract hwl hfin rest
      (f ⟨a, ha_supp⟩).1 (M.evalAssign a s) (M.evalAssign a t)
      hm_next_mem hs_next ht_next hrest_s⟩

/-- Consequence of Lemma 1 (`main.tex:411`): if node `n` is covered by `n'` in a finished
well-labeled PASG, then every valid command-assignment trace from `L_c(n)` is also valid
from `L_c(n')`. -/
theorem covered_trace_simulation {P : PASG M D N} (hwl : P.WellLabeled) (hfin : P.Finished)
    {n n' : N} (hcov : (n, n') ∈ P.coverEdges)
    (seq : List (Cmd × SymbolicMDP.Assignment V Expr))
    (hseq : ValidCmdAssignSeq M (P.concreteLabel n) seq) :
    ValidCmdAssignSeq M (P.concreteLabel n') seq :=
  validCmdAssignSeq_of_same_abstract hwl hfin seq n' (P.concreteLabel n) (P.concreteLabel n')
    (hwl.cover_mem hcov).2 (hwl.c1 hcov) (hwl.a1 n' (hwl.cover_mem hcov).2) hseq

end PASG

end

end Papers.arxiv_2406_00824
