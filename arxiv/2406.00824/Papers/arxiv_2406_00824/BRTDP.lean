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

public import Papers.arxiv_2406_00824.Soundness
public import Mathlib.Logic.Relation

/-!
# Soundness of Lazy Abstraction Combined with BRTDP

This module formalizes Bounded Real-Time Dynamic Programming (BRTDP) interleaved with
on-the-fly PASG exploration and refinement (`main.tex:319-332`, `479-509`), and proves:

* **Lemma 4 (`thm:upper_brtdp_soundness`, `main.tex:479-494`)**: the maximal target
  reachability probability is always at most `U(n₀)`.
* **Lemma 5 (`thm:lower_brtdp_soundness`, `main.tex:496-504`)**: the maximal target
  reachability probability is always at least `L(n₀)`.
* **Theorem 2 (`thm:bi_brtdp_soundness`, `main.tex:327-329`, `506-509`)**: the maximal
  target reachability probability always lies in `[L(n₀), U(n₀)]`.

The inductive proof strengthens the point-wise concrete bound `L(n) ≤ V(L_c(n)) ≤ U(n)` to
the abstract-label invariant `∀ n ∈ N, ∀ s ∈ γ(L_a(n)), L(n) ≤ V(s) ≤ U(n)`, which is
preserved directly by expansion, covering, abstract-label strengthening (refinement),
cover-edge removal, Bellman backups on well-labeled expanded nodes, and cover-edge value
propagation under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_00824.BRTDPState`: in-progress PASG together with expanded node set
  and upper/lower value functions `U, L : N → ℝ≥0∞`.
* `Papers.arxiv_2406_00824.PASG.bellmanOp`: Bellman backup operator on a PASG node.
* `Papers.arxiv_2406_00824.BRTDPStep` and `BRTDPReachable`: operational transition system
  and multi-step reachability for BRTDP combined with PASG construction steps.

## Main results

* `Papers.arxiv_2406_00824.upper_brtdp_soundness`: Lemma 4 (`thm:upper_brtdp_soundness`).
* `Papers.arxiv_2406_00824.lower_brtdp_soundness`: Lemma 5 (`thm:lower_brtdp_soundness`).
* `Papers.arxiv_2406_00824.bi_brtdp_soundness`: Theorem 2 (`thm:bi_brtdp_soundness`).
-/

open scoped ENNReal

namespace Papers.arxiv_2406_00824

public section

variable {V : Type*} {R : V → Type*} {BExpr : Type*} {Expr : V → Type*} {Cmd : Type*}
variable {Abs : Type*} [PartialOrder Abs] [BoundedOrder Abs]

namespace PASG

variable {M : SymbolicMDP V R BExpr Expr Cmd}
variable {D : AbstractDomain (SymbolicMDP.Val V R) Abs}
variable {N : Type*}

/-- Local well-labeling constraints on an expanded PASG node `n` needed to perform a
Bellman update: A2 holds at `n`, every outgoing transition edge from `n` satisfies B1 and
B2, and every command enabled in `L_c(n)` has an outgoing transition edge from `n`. -/
structure NodeExpandedValid (P : PASG M D N) (n : N) : Prop where
  /-- A2 holds at node `n`. -/
  a2 : ∀ c : Cmd,
    D.evalBExprAbs M (M.cmdGuard c) (P.abstractLabel n) =
      ThreeVal.ofBool (M.evalBExpr (M.cmdGuard c) (P.concreteLabel n))
  /-- B1 holds for all outgoing edges from `n`. -/
  b1 : ∀ {c d}, (n, c, d) ∈ P.transEdges → M.CmdEnabled (P.concreteLabel n) c
  /-- B2 holds for all outgoing edges from `n`. -/
  b2 : ∀ {c d}, (n, c, d) ∈ P.transEdges → P.EdgeConsistent n c d
  /-- Every command enabled in `L_c(n)` has an outgoing edge from `n`. -/
  complete : ∀ c : Cmd, M.CmdEnabled (P.concreteLabel n) c →
    ∃ d : PMF N, (n, c, d) ∈ P.transEdges

/-- Bellman backup operator at node `n` for maximal reachability probability w.r.t. target
formula `φ` (`main.tex:485-489`): returns `1` at target nodes and
`⨆_{(n, c, d) ∈ E_T} ∑'_m d(m) * f(m)` at non-target nodes (which equals `0` at non-target
absorbing nodes with no outgoing transition edges). -/
noncomputable def bellmanOp (P : PASG M D N) (φ : BExpr) (f : N → ℝ≥0∞) (n : N) : ℝ≥0∞ :=
  if M.evalBExpr φ (P.concreteLabel n) = true then 1
  else ⨆ (c : Cmd) (d : PMF N) (_ : (n, c, d) ∈ P.transEdges), ∑' m : N, d m * f m

theorem bellmanOp_of_target (P : PASG M D N) (φ : BExpr) (f : N → ℝ≥0∞) {n : N}
    (ht : M.evalBExpr φ (P.concreteLabel n) = true) :
    P.bellmanOp φ f n = 1 := by
  simp [bellmanOp, ht]

theorem bellmanOp_of_not_target (P : PASG M D N) (φ : BExpr) (f : N → ℝ≥0∞) {n : N}
    (ht : M.evalBExpr φ (P.concreteLabel n) ≠ true) :
    P.bellmanOp φ f n =
      ⨆ (c : Cmd) (d : PMF N) (_ : (n, c, d) ∈ P.transEdges), ∑' m : N, d m * f m := by
  simp [bellmanOp, ht]

end PASG

/-- State of the combined lazy-abstraction BRTDP algorithm (`main.tex:319-332`): an
in-progress PASG together with the set of expanded nodes and upper/lower value
approximations `U, L : N → ℝ≥0∞`. -/
structure BRTDPState (M : SymbolicMDP V R BExpr Expr Cmd)
    (D : AbstractDomain (SymbolicMDP.Val V R) Abs) (N : Type*) where
  /-- Current in-progress PASG. -/
  pasg : PASG M D N
  /-- Nodes that have been expanded so far. -/
  expanded : Set N
  /-- Upper bound function `U : N → [0, 1]`. -/
  upper : N → ℝ≥0∞
  /-- Lower bound function `L : N → [0, 1]`. -/
  lower : N → ℝ≥0∞

namespace BRTDPState

variable {M : SymbolicMDP V R BExpr Expr Cmd}
variable {D : AbstractDomain (SymbolicMDP.Val V R) Abs}
variable {N : Type*}

/-- Initial state of lazy-abstraction BRTDP (`main.tex:284, 485`): single unexpanded
initial node `n₀` with `L_c(n₀) = val₀`, `L_a(n₀) = ⊤`, `U(n₀) = 1`, `L(n₀) = 0`. -/
@[expose] def init (n₀ : N) : BRTDPState M D N where
  pasg := {
    nodes := {n₀}
    init := n₀
    transEdges := ∅
    coverEdges := ∅
    concreteLabel := fun _ => M.initVal
    abstractLabel := fun _ => ⊤
  }
  expanded := ∅
  upper := fun _ => 1
  lower := fun _ => 0

@[simp]
theorem init_nodes (n₀ : N) : (init (M := M) (D := D) n₀).pasg.nodes = {n₀} := by
  rfl

@[simp]
theorem init_init (n₀ : N) : (init (M := M) (D := D) n₀).pasg.init = n₀ := by
  rfl

@[simp]
theorem init_transEdges (n₀ : N) : (init (M := M) (D := D) n₀).pasg.transEdges = ∅ := by
  rfl

@[simp]
theorem init_coverEdges (n₀ : N) : (init (M := M) (D := D) n₀).pasg.coverEdges = ∅ := by
  rfl

@[simp]
theorem init_concreteLabel (n₀ n : N) :
    (init (M := M) (D := D) n₀).pasg.concreteLabel n = M.initVal := by
  rfl

@[simp]
theorem init_abstractLabel (n₀ n : N) :
    (init (M := M) (D := D) n₀).pasg.abstractLabel n = ⊤ := by
  rfl

@[simp]
theorem init_expanded (n₀ : N) : (init (M := M) (D := D) n₀).expanded = ∅ := by
  rfl

@[simp]
theorem init_upper (n₀ n : N) : (init (M := M) (D := D) n₀).upper n = 1 := by
  rfl

@[simp]
theorem init_lower (n₀ n : N) : (init (M := M) (D := D) n₀).lower n = 0 := by
  rfl

/-- Basic structural invariant of an in-progress PASG during BRTDP: `n₀ ∈ N`,
`L_c(n₀) = val₀`, and constraint A1 (`∀ n ∈ N, L_c(n) ∈ γ(L_a(n))`). -/
def BasicInv (st : BRTDPState M D N) : Prop :=
  st.pasg.init ∈ st.pasg.nodes ∧
    st.pasg.concreteLabel st.pasg.init = M.initVal ∧
    ∀ n ∈ st.pasg.nodes, st.pasg.concreteLabel n ∈ D.gamma (st.pasg.abstractLabel n)

/-- Soundness invariant for the upper bound `U`: for every existing node `n` and every
concrete state `s ∈ γ(L_a(n))`, `V(s) ≤ U(n)`. -/
def UpperInv (φ : BExpr) (st : BRTDPState M D N) : Prop :=
  ∀ n ∈ st.pasg.nodes, ∀ s ∈ D.gamma (st.pasg.abstractLabel n),
    M.toMDP.maxReachProbFrom (M.targetStates φ) s ≤ st.upper n

/-- Soundness invariant for the lower bound `L`: for every existing node `n` and every
concrete state `s ∈ γ(L_a(n))`, `L(n) ≤ V(s)`. -/
def LowerInv (φ : BExpr) (st : BRTDPState M D N) : Prop :=
  ∀ n ∈ st.pasg.nodes, ∀ s ∈ D.gamma (st.pasg.abstractLabel n),
    st.lower n ≤ M.toMDP.maxReachProbFrom (M.targetStates φ) s

end BRTDPState

/-- One atomic step of BRTDP interleaved with PASG exploration and refinement
(`main.tex:283-301, 319-332, 479-509`). -/
inductive BRTDPStep {M : SymbolicMDP V R BExpr Expr Cmd}
    {D : AbstractDomain (SymbolicMDP.Val V R) Abs} {N : Type*} [DecidableEq N]
    (φ : BExpr) : BRTDPState M D N → BRTDPState M D N → Prop
  /-- Expand an unexpanded non-covered node `n`: optionally strengthen `L_a(n)` keeping
  `L_c(n) ∈ γ(L_a'(n))`, add fresh unexpanded children initialized to `L_a = ⊤`, `U = 1`,
  `L = 0`, add transition edges from `n`, and mark `n` expanded (`main.tex:289-291`). -/
  | expand (st st' : BRTDPState M D N) (n : N) (newNodes : Set N) :
      n ∈ st.pasg.nodes →
      n ∉ st.expanded →
      ¬ st.pasg.IsCovered n →
      Disjoint st.pasg.nodes newNodes →
      st'.pasg.init = st.pasg.init →
      st'.pasg.nodes = st.pasg.nodes ∪ newNodes →
      (∀ m ∈ st.pasg.nodes, st'.pasg.concreteLabel m = st.pasg.concreteLabel m) →
      (∀ m ∈ st.pasg.nodes, st'.pasg.abstractLabel m ≤ st.pasg.abstractLabel m) →
      (∀ m ∈ st.pasg.nodes,
        st'.pasg.concreteLabel m ∈ D.gamma (st'.pasg.abstractLabel m)) →
      (∀ m ∈ newNodes, st'.pasg.abstractLabel m = ⊤) →
      (∀ m ∈ st.pasg.nodes, st'.upper m = st.upper m ∧ st'.lower m = st.lower m) →
      (∀ m ∈ newNodes, st'.upper m = 1 ∧ st'.lower m = 0) →
      st'.expanded = st.expanded ∪ {n} →
      BRTDPStep φ st st'
  /-- Add a covering edge `(n, n')` while strengthening `L_a(n)` so that C1 and C2 hold
  (`main.tex:287`). -/
  | cover (st : BRTDPState M D N) (n n' : N) (sHat' : Abs) :
      n ∈ st.pasg.nodes →
      n' ∈ st.pasg.nodes →
      n ≠ n' →
      ¬ st.pasg.IsCovered n' →
      st.pasg.concreteLabel n ∈ D.gamma (st.pasg.abstractLabel n') →
      sHat' ≤ st.pasg.abstractLabel n →
      sHat' ≤ st.pasg.abstractLabel n' →
      st.pasg.concreteLabel n ∈ D.gamma sHat' →
      BRTDPStep φ st {
        st with
        pasg := {
          st.pasg with
          coverEdges := st.pasg.coverEdges ∪ {(n, n')}
          abstractLabel := Function.update st.pasg.abstractLabel n sHat'
        }
      }
  /-- Refinement strengthening: replace `L_a(n)` with a stronger abstract state `sHat' ≤ L_a(n)`
  still containing `L_c(n)` (`main.tex:293-300`, e.g. via `block` or sequence interpolation). -/
  | refineLabel (st : BRTDPState M D N) (n : N) (sHat' : Abs) :
      n ∈ st.pasg.nodes →
      sHat' ≤ st.pasg.abstractLabel n →
      st.pasg.concreteLabel n ∈ D.gamma sHat' →
      BRTDPStep φ st {
        st with
        pasg := {
          st.pasg with
          abstractLabel := Function.update st.pasg.abstractLabel n sHat'
        }
      }
  /-- Refinement cover removal: remove a covering edge `(n, n')` from `E_C`
  (`main.tex:294`). -/
  | removeCover (st : BRTDPState M D N) (n n' : N) :
      (n, n') ∈ st.pasg.coverEdges →
      BRTDPStep φ st {
        st with
        pasg := {
          st.pasg with
          coverEdges := st.pasg.coverEdges \ {(n, n')}
        }
      }
  /-- BRTDP Bellman backup of `U` at a well-labeled expanded non-covered node `n`
  (`main.tex:488`). -/
  | bellmanUpdateU (st : BRTDPState M D N) (n : N) :
      n ∈ st.pasg.nodes →
      n ∈ st.expanded →
      ¬ st.pasg.IsCovered n →
      st.pasg.NodeExpandedValid n →
      BRTDPStep φ st {
        st with
        upper := Function.update st.upper n (st.pasg.bellmanOp φ st.upper n)
      }
  /-- BRTDP Bellman backup of `L` at a well-labeled expanded non-covered node `n`
  (`main.tex:501`). -/
  | bellmanUpdateL (st : BRTDPState M D N) (n : N) :
      n ∈ st.pasg.nodes →
      n ∈ st.expanded →
      ¬ st.pasg.IsCovered n →
      st.pasg.NodeExpandedValid n →
      BRTDPStep φ st {
        st with
        lower := Function.update st.lower n (st.pasg.bellmanOp φ st.lower n)
      }
  /-- BRTDP cover-edge propagation of `U` from coverer `n'` to covered node `n`
  (`main.tex:489`). -/
  | coverUpdateU (st : BRTDPState M D N) (n n' : N) :
      n ∈ st.pasg.nodes →
      n' ∈ st.pasg.nodes →
      (n, n') ∈ st.pasg.coverEdges →
      st.pasg.abstractLabel n ≤ st.pasg.abstractLabel n' →
      BRTDPStep φ st {
        st with
        upper := Function.update st.upper n (st.upper n')
      }
  /-- BRTDP cover-edge propagation of `L` from coverer `n'` to covered node `n`
  (`main.tex:503`). -/
  | coverUpdateL (st : BRTDPState M D N) (n n' : N) :
      n ∈ st.pasg.nodes →
      n' ∈ st.pasg.nodes →
      (n, n') ∈ st.pasg.coverEdges →
      st.pasg.abstractLabel n ≤ st.pasg.abstractLabel n' →
      BRTDPStep φ st {
        st with
        lower := Function.update st.lower n (st.lower n')
      }

/-- Multi-step reachability in the combined lazy-abstraction BRTDP transition system
starting from initial node `n₀`. -/
def BRTDPReachable {M : SymbolicMDP V R BExpr Expr Cmd}
    {D : AbstractDomain (SymbolicMDP.Val V R) Abs} {N : Type*} [DecidableEq N]
    (φ : BExpr) (n₀ : N) (st : BRTDPState M D N) : Prop :=
  Relation.ReflTransGen (BRTDPStep φ) (BRTDPState.init n₀) st

theorem brtdpReachable_iff {M : SymbolicMDP V R BExpr Expr Cmd}
    {D : AbstractDomain (SymbolicMDP.Val V R) Abs} {N : Type*} [DecidableEq N]
    (φ : BExpr) (n₀ : N) (st : BRTDPState M D N) :
    BRTDPReachable φ n₀ st ↔ Relation.ReflTransGen (BRTDPStep φ) (BRTDPState.init n₀) st := by
  rfl

section Invariants

variable {M : SymbolicMDP V R BExpr Expr Cmd}
variable {D : AbstractDomain (SymbolicMDP.Val V R) Abs}
variable {N : Type*}

private theorem basicInv_init (n₀ : N) : (BRTDPState.init (M := M) (D := D) n₀).BasicInv := by
  refine ⟨Set.mem_singleton n₀, rfl, ?_⟩
  intro n _
  simp

private theorem upperInv_init (φ : BExpr) (n₀ : N) :
    (BRTDPState.init (M := M) (D := D) n₀).UpperInv φ := by
  intro n _ s _
  exact M.toMDP.maxReachProbFrom_le_one (M.targetStates φ) s

private theorem lowerInv_init (φ : BExpr) (n₀ : N) :
    (BRTDPState.init (M := M) (D := D) n₀).LowerInv φ := by
  intro n _ s _
  exact zero_le

variable [DecidableEq N]

private theorem basicInv_step {φ : BExpr} {st st' : BRTDPState M D N}
    (hstep : BRTDPStep φ st st') (hinv : st.BasicInv) : st'.BasicInv := by
  rcases hinv with ⟨hinit_mem, hinit_conc, ha1⟩
  cases hstep with
  | expand _ n newNodes _ _ _ _ hinit_eq hnodes_eq hconc_old _ ha1_old htop_new _ _ _ =>
    refine ⟨?_, ?_, ?_⟩
    · rw [hinit_eq, hnodes_eq]; exact Or.inl hinit_mem
    · rw [hinit_eq, hconc_old st.pasg.init hinit_mem, hinit_conc]
    · intro m hm
      rw [hnodes_eq] at hm
      rcases hm with hm_old | hm_new
      · exact ha1_old m hm_old
      · rw [htop_new m hm_new, D.gamma_top]; trivial
  | cover n n' sHat' _ _ _ _ _ _ _ hmem_sHat =>
    refine ⟨hinit_mem, hinit_conc, ?_⟩
    intro m hm
    by_cases hmn : m = n
    · subst hmn; simpa using hmem_sHat
    · simpa [Function.update_of_ne hmn] using ha1 m hm
  | refineLabel n sHat' _ _ hmem_sHat =>
    refine ⟨hinit_mem, hinit_conc, ?_⟩
    intro m hm
    by_cases hmn : m = n
    · subst hmn; simpa using hmem_sHat
    · simpa [Function.update_of_ne hmn] using ha1 m hm
  | removeCover _ _ _ =>
    exact ⟨hinit_mem, hinit_conc, ha1⟩
  | bellmanUpdateU _ _ _ _ _ =>
    exact ⟨hinit_mem, hinit_conc, ha1⟩
  | bellmanUpdateL _ _ _ _ _ =>
    exact ⟨hinit_mem, hinit_conc, ha1⟩
  | coverUpdateU _ _ _ _ _ _ =>
    exact ⟨hinit_mem, hinit_conc, ha1⟩
  | coverUpdateL _ _ _ _ _ _ =>
    exact ⟨hinit_mem, hinit_conc, ha1⟩

private theorem upperInv_step {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    {st st' : BRTDPState M D N} (hstep : BRTDPStep φ st st')
    (hbasic : st.BasicInv) (hU : st.UpperInv φ) : st'.UpperInv φ := by
  classical
  cases hstep with
  | expand _ n newNodes _ _ _ _ _ hnodes_eq _ habs_le _ _ hUL_old hUL_new _ =>
    intro m hm s hs
    rw [hnodes_eq] at hm
    rcases hm with hm_old | hm_new
    · rw [(hUL_old m hm_old).1]
      exact hU m hm_old s (D.mem_gamma_of_le (habs_le m hm_old) hs)
    · rw [(hUL_new m hm_new).1]
      exact M.toMDP.maxReachProbFrom_le_one (M.targetStates φ) s
  | cover n n' sHat' _ _ _ _ _ hsHat_le _ _ =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self] at hs
      exact hU m hm s (D.mem_gamma_of_le hsHat_le hs)
    · simp only [Function.update_of_ne hmn] at hs
      exact hU m hm s hs
  | refineLabel n sHat' _ hsHat_le _ =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self] at hs
      exact hU m hm s (D.mem_gamma_of_le hsHat_le hs)
    · simp only [Function.update_of_ne hmn] at hs
      exact hU m hm s hs
  | removeCover _ _ _ =>
    exact hU
  | bellmanUpdateL _ _ _ _ _ =>
    exact hU
  | coverUpdateL _ _ _ _ _ _ =>
    exact hU
  | coverUpdateU n n' _ hn' _ hle =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self]
      exact hU n' hn' s (D.mem_gamma_of_le hle hs)
    · simp only [Function.update_of_ne hmn]
      exact hU m hm s hs
  | bellmanUpdateU n hn _ _ hvalid =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self]
      have ha1_n : st.pasg.concreteLabel m ∈ D.gamma (st.pasg.abstractLabel m) := hbasic.2.2 m hn
      have hφ_eq : M.evalBExpr φ s = M.evalBExpr φ (st.pasg.concreteLabel m) := by
        rcases hφ with ⟨cφ, rfl⟩
        exact (D.evalBExprAbs_eq_ofBool_iff M ha1_n).mp (hvalid.a2 cφ) s hs
      by_cases htarget : M.evalBExpr φ (st.pasg.concreteLabel m) = true
      · rw [st.pasg.bellmanOp_of_target φ st.upper htarget]
        exact M.toMDP.maxReachProbFrom_le_one (M.targetStates φ) s
      · rw [st.pasg.bellmanOp_of_not_target φ st.upper htarget]
        have hs_nt : s ∉ M.targetStates φ := by
          rw [M.mem_targetStates_iff, hφ_eq]
          exact htarget
        rw [M.toMDP.maxReachProbFrom_eq_bellman_of_not_mem (M.targetStates φ) hs_nt]
        refine iSup₂_le fun c hc => ?_
        have hcmd_s : M.CmdEnabled s c := (M.toMDP_enabled_iff s c).mp hc
        have hcmd_n : M.CmdEnabled (st.pasg.concreteLabel m) c := by
          have hall := (D.evalBExprAbs_eq_ofBool_iff M ha1_n).mp (hvalid.a2 c) s hs
          rw [M.cmdEnabled_iff] at hcmd_s ⊢
          rwa [← hall]
        obtain ⟨d, hed⟩ := hvalid.complete c hcmd_n
        obtain ⟨f, hf⟩ := (st.pasg.edgeConsistent_iff m c d).mp (hvalid.b2 hed)
        refine le_iSup_of_le c (le_iSup_of_le d (le_iSup_of_le hed ?_))
        rw [M.tsum_toMDP_trans_mul hcmd_s]
        refine PASG.le_tsum_mul_of_edgeEquiv f (fun a => (hf a).1) _ _ fun a => ?_
        have hspec := hf a
        exact hU (f a).1 hspec.2.1 (M.evalAssign a.1 s)
          (D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M hs))
    · simp only [Function.update_of_ne hmn]
      exact hU m hm s hs

private theorem lowerInv_step {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    {st st' : BRTDPState M D N} (hstep : BRTDPStep φ st st')
    (hbasic : st.BasicInv) (hL : st.LowerInv φ) : st'.LowerInv φ := by
  classical
  cases hstep with
  | expand _ n newNodes _ _ _ _ _ hnodes_eq _ habs_le _ _ hUL_old hUL_new _ =>
    intro m hm s hs
    rw [hnodes_eq] at hm
    rcases hm with hm_old | hm_new
    · rw [(hUL_old m hm_old).2]
      exact hL m hm_old s (D.mem_gamma_of_le (habs_le m hm_old) hs)
    · rw [(hUL_new m hm_new).2]
      exact zero_le
  | cover n n' sHat' _ _ _ _ _ hsHat_le _ _ =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self] at hs
      exact hL m hm s (D.mem_gamma_of_le hsHat_le hs)
    · simp only [Function.update_of_ne hmn] at hs
      exact hL m hm s hs
  | refineLabel n sHat' _ hsHat_le _ =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self] at hs
      exact hL m hm s (D.mem_gamma_of_le hsHat_le hs)
    · simp only [Function.update_of_ne hmn] at hs
      exact hL m hm s hs
  | removeCover _ _ _ =>
    exact hL
  | bellmanUpdateU _ _ _ _ _ =>
    exact hL
  | coverUpdateU _ _ _ _ _ _ =>
    exact hL
  | coverUpdateL n n' _ hn' _ hle =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self]
      exact hL n' hn' s (D.mem_gamma_of_le hle hs)
    · simp only [Function.update_of_ne hmn]
      exact hL m hm s hs
  | bellmanUpdateL n hn _ _ hvalid =>
    intro m hm s hs
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self]
      have ha1_n : st.pasg.concreteLabel m ∈ D.gamma (st.pasg.abstractLabel m) := hbasic.2.2 m hn
      have hφ_eq : M.evalBExpr φ s = M.evalBExpr φ (st.pasg.concreteLabel m) := by
        rcases hφ with ⟨cφ, rfl⟩
        exact (D.evalBExprAbs_eq_ofBool_iff M ha1_n).mp (hvalid.a2 cφ) s hs
      by_cases htarget : M.evalBExpr φ (st.pasg.concreteLabel m) = true
      · rw [st.pasg.bellmanOp_of_target φ st.lower htarget]
        have hs_t : s ∈ M.targetStates φ := by
          rw [M.mem_targetStates_iff, hφ_eq]
          exact htarget
        rw [M.toMDP.maxReachProbFrom_of_mem hs_t]
      · rw [st.pasg.bellmanOp_of_not_target φ st.lower htarget]
        have hs_nt : s ∉ M.targetStates φ := by
          rw [M.mem_targetStates_iff, hφ_eq]
          exact htarget
        rw [M.toMDP.maxReachProbFrom_eq_bellman_of_not_mem (M.targetStates φ) hs_nt]
        refine iSup_le fun c => iSup_le fun d => iSup_le fun hed => ?_
        have hcmd_n : M.CmdEnabled (st.pasg.concreteLabel m) c := hvalid.b1 hed
        have hcmd_s : M.CmdEnabled s c := by
          have hall := (D.evalBExprAbs_eq_ofBool_iff M ha1_n).mp (hvalid.a2 c) s hs
          rw [M.cmdEnabled_iff] at hcmd_n ⊢
          rwa [hall]
        have hen_s : M.toMDP.Enabled s c := (M.toMDP_enabled_iff s c).mpr hcmd_s
        obtain ⟨f, hf⟩ := (st.pasg.edgeConsistent_iff m c d).mp (hvalid.b2 hed)
        refine le_iSup₂_of_le c hen_s ?_
        rw [M.tsum_toMDP_trans_mul hcmd_s]
        refine PASG.tsum_mul_le_of_edgeEquiv f (fun a => (hf a).1) _ _ fun a => ?_
        have hspec := hf a
        exact hL (f a).1 hspec.2.1 (M.evalAssign a.1 s)
          (D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M hs))
    · simp only [Function.update_of_ne hmn]
      exact hL m hm s hs

/-- Full inductive invariant of combined lazy-abstraction BRTDP: every reachable state
satisfies `BasicInv`, `UpperInv`, and `LowerInv`. -/
theorem brtdp_invariants {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ) {n₀ : N}
    {st : BRTDPState M D N} (hreach : BRTDPReachable φ n₀ st) :
    st.BasicInv ∧ st.UpperInv φ ∧ st.LowerInv φ := by
  induction hreach with
  | refl => exact ⟨basicInv_init n₀, upperInv_init φ n₀, lowerInv_init φ n₀⟩
  | tail _ hstep ih =>
    exact ⟨basicInv_step hstep ih.1,
      upperInv_step hφ hstep ih.1 ih.2.1,
      lowerInv_step hφ hstep ih.1 ih.2.2⟩

end Invariants

section PaperStatements

variable {M₀ : SymbolicMDP V R BExpr Expr Cmd} {φ : BExpr}
variable {D : AbstractDomain (SymbolicMDP.Val V R) Abs} {N : Type*} [DecidableEq N]

/-- **Lemma 4 (`thm:upper_brtdp_soundness`, `main.tex:479-494`)**:
at every state reachable by BRTDP interleaved with PASG construction and refinement steps,
the maximal probability of reaching a target state in `M₀` is at most `U(n₀)`. -/
theorem upper_brtdp_soundness {n₀ : N} {st : BRTDPState (M₀.addTargetCmd φ) D N}
    (hreach : BRTDPReachable φ n₀ st) :
    M₀.toMDP.maxReachProb (M₀.targetStates φ) ≤ st.upper st.pasg.init := by
  obtain ⟨⟨hinit_mem, hinit_conc, ha1⟩, hU, _⟩ :=
    brtdp_invariants ⟨none, M₀.addTargetCmd_cmdGuard_none φ⟩ hreach
  rw [← M₀.maxReachProb_addTargetCmd φ, ← M₀.addTargetCmd_targetStates φ,
    MDP.maxReachProb_eq_maxReachProbFrom]
  have hmem_abs :
      (M₀.addTargetCmd φ).toMDP.init ∈ D.gamma (st.pasg.abstractLabel st.pasg.init) := by
    simpa [SymbolicMDP.toMDP_init, hinit_conc] using ha1 st.pasg.init hinit_mem
  exact hU st.pasg.init hinit_mem _ hmem_abs

/-- **Lemma 5 (`thm:lower_brtdp_soundness`, `main.tex:496-504`)**:
at every state reachable by BRTDP interleaved with PASG construction and refinement steps,
the maximal probability of reaching a target state in `M₀` is at least `L(n₀)`. -/
theorem lower_brtdp_soundness {n₀ : N} {st : BRTDPState (M₀.addTargetCmd φ) D N}
    (hreach : BRTDPReachable φ n₀ st) :
    st.lower st.pasg.init ≤ M₀.toMDP.maxReachProb (M₀.targetStates φ) := by
  obtain ⟨⟨hinit_mem, hinit_conc, ha1⟩, _, hL⟩ :=
    brtdp_invariants ⟨none, M₀.addTargetCmd_cmdGuard_none φ⟩ hreach
  rw [← M₀.maxReachProb_addTargetCmd φ, ← M₀.addTargetCmd_targetStates φ,
    MDP.maxReachProb_eq_maxReachProbFrom]
  have hmem_abs :
      (M₀.addTargetCmd φ).toMDP.init ∈ D.gamma (st.pasg.abstractLabel st.pasg.init) := by
    simpa [SymbolicMDP.toMDP_init, hinit_conc] using ha1 st.pasg.init hinit_mem
  exact hL st.pasg.init hinit_mem _ hmem_abs

/-- **Theorem 2 (`thm:bi_brtdp_soundness`, `main.tex:327-329`, `506-509`)**:
at every state reachable by BRTDP interleaved with PASG construction and refinement steps,
the maximal probability of reaching a target state in `M₀` always lies between `L(n₀)`
and `U(n₀)`. -/
theorem bi_brtdp_soundness {n₀ : N} {st : BRTDPState (M₀.addTargetCmd φ) D N}
    (hreach : BRTDPReachable φ n₀ st) :
    st.lower st.pasg.init ≤ M₀.toMDP.maxReachProb (M₀.targetStates φ) ∧
      M₀.toMDP.maxReachProb (M₀.targetStates φ) ≤ st.upper st.pasg.init :=
  ⟨lower_brtdp_soundness hreach, upper_brtdp_soundness hreach⟩

end PaperStatements

end

end Papers.arxiv_2406_00824
