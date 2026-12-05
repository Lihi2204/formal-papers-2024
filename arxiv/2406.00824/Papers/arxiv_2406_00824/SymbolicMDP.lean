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

public import Papers.arxiv_2406_00824.MDP
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Symbolic MDPs, Target-Command Extension, and Assignment-Labeled MDPs

This module formalizes symbolic MDPs (`main.tex:141-155`), extension by the target command
`(φ, δ_id)` (`main.tex:229-232`), and the assignment-labeled MDP `M'` used in the proof of
Lemma 3 (`thm:lower_soundness`, `main.tex:468`) and Lemma 4 (`thm:upper_brtdp_soundness`,
`main.tex:484`), proving exact equality of maximal and minimal reachability probabilities
across both constructions under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_00824.SymbolicMDP`: variable-and-guarded-command symbolic MDP.
* `Papers.arxiv_2406_00824.SymbolicMDP.toMDP`: concrete MDP semantics of a symbolic MDP.
* `Papers.arxiv_2406_00824.SymbolicMDP.addTargetCmd`: command-set extension by `(φ, δ_id)`.
* `Papers.arxiv_2406_00824.SymbolicMDP.assignMDP`: assignment-labeled MDP `M'`.

## Main results

* `Papers.arxiv_2406_00824.SymbolicMDP.maxReachProb_addTargetCmd` and
  `SymbolicMDP.minReachProb_addTargetCmd`: extending by the target command preserves both
  maximal and minimal reachability probabilities.
* `Papers.arxiv_2406_00824.SymbolicMDP.maxReachProb_assignMDP` and
  `SymbolicMDP.minReachProb_assignMDP`: exact equality of maximal and minimal reachability
  probabilities between `M'` and `M`.
-/

open scoped ENNReal

namespace Papers.arxiv_2406_00824

public section

/-- A symbolic MDP (`main.tex:141-147`) specified by a variable set `V`, value domains
`R v`, Boolean expressions `BExpr`, typed variable expressions `Expr v`, and guarded
probabilistic commands `Cmd`. -/
structure SymbolicMDP (V : Type*) (R : V → Type*) (BExpr : Type*)
    (Expr : V → Type*) (Cmd : Type*) where
  /-- Initial valuation `val₀` (`∀ v, val₀ v = v₀`). -/
  initVal : ∀ v : V, R v
  /-- Evaluation of Boolean expressions `eval(b, val)`. -/
  evalBExpr : BExpr → (∀ v : V, R v) → Bool
  /-- Evaluation of variable-typed expressions `eval(e, val)`. -/
  evalExpr : ∀ {v : V}, Expr v → (∀ w : V, R w) → R v
  /-- Variable identity expressions representing the identity assignment `id` (`main.tex:231`). -/
  idExpr : ∀ v : V, Expr v
  /-- Evaluating `idExpr v` returns `val v`. -/
  evalExpr_id : ∀ (v : V) (val : ∀ w : V, R w), evalExpr (idExpr v) val = val v
  /-- Guard `g_c ∈ ℬ_𝒱` of each command `c ∈ 𝒞`. -/
  cmdGuard : Cmd → BExpr
  /-- Result distribution `d_c ∈ 𝔻(𝒜_𝒱)` over assignments for each command `c ∈ 𝒞`. -/
  cmdDist : Cmd → PMF (∀ v : V, Expr v)

namespace SymbolicMDP

variable {V : Type*} {R : V → Type*} {BExpr : Type*} {Expr : V → Type*} {Cmd : Type*}

/-- Concrete valuations `VAL_𝒱` (`main.tex:142`). -/
abbrev Val (V : Type*) (R : V → Type*) := ∀ v : V, R v

/-- Symbolic assignments `𝒜_𝒱` (`main.tex:144`). -/
abbrev Assignment (V : Type*) (Expr : V → Type*) := ∀ v : V, Expr v

/-- Evaluate an assignment `a ∈ 𝒜_𝒱` at valuation `val` (`main.tex:144`). -/
def evalAssign (M : SymbolicMDP V R BExpr Expr Cmd) (a : Assignment V Expr)
    (val : Val V R) : Val V R :=
  fun v => M.evalExpr (a v) val

theorem evalAssign_apply (M : SymbolicMDP V R BExpr Expr Cmd) (a : Assignment V Expr)
    (val : Val V R) (v : V) :
    M.evalAssign a val v = M.evalExpr (a v) val := by
  rfl

/-- The identity assignment `id ∈ 𝒜_𝒱` (`main.tex:231`). -/
def idAssign (M : SymbolicMDP V R BExpr Expr Cmd) : Assignment V Expr :=
  M.idExpr

@[simp]
theorem evalAssign_idAssign (M : SymbolicMDP V R BExpr Expr Cmd) (val : Val V R) :
    M.evalAssign M.idAssign val = val := by
  funext v
  exact M.evalExpr_id v val

/-- Evaluate an assignment distribution `d ∈ 𝔻(𝒜_𝒱)` at valuation `val` (`main.tex:144`). -/
noncomputable def evalDist (M : SymbolicMDP V R BExpr Expr Cmd)
    (d : PMF (Assignment V Expr)) (val : Val V R) : PMF (Val V R) :=
  PMF.map (fun a => M.evalAssign a val) d

theorem evalDist_apply (M : SymbolicMDP V R BExpr Expr Cmd)
    (d : PMF (Assignment V Expr)) (val val' : Val V R) :
    M.evalDist d val val' =
      ∑' a, by classical exact if val' = M.evalAssign a val then d a else 0 := by
  classical
  rw [evalDist, PMF.map_apply]

/-- Command `c` is enabled at valuation `val` iff `eval(g_c, val) = True` (`main.tex:146`). -/
def CmdEnabled (M : SymbolicMDP V R BExpr Expr Cmd) (val : Val V R) (c : Cmd) : Prop :=
  M.evalBExpr (M.cmdGuard c) val = true

theorem cmdEnabled_iff (M : SymbolicMDP V R BExpr Expr Cmd) (val : Val V R) (c : Cmd) :
    M.CmdEnabled val c ↔ M.evalBExpr (M.cmdGuard c) val = true :=
  Iff.rfl

/-- Target state set `{ val | eval(φ, val) = True }` for target formula `φ` (`main.tex:229`). -/
def targetStates (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) : Set (Val V R) :=
  { val | M.evalBExpr φ val = true }

theorem mem_targetStates_iff (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) (val : Val V R) :
    val ∈ M.targetStates φ ↔ M.evalBExpr φ val = true :=
  Iff.rfl

/-- The concrete MDP induced by a symbolic MDP (`main.tex:146`). -/
noncomputable def toMDP (M : SymbolicMDP V R BExpr Expr Cmd) : MDP (Val V R) Cmd where
  trans val c val' :=
    if M.evalBExpr (M.cmdGuard c) val = true then M.evalDist (M.cmdDist c) val val' else 0
  sum_eq_zero_or_one val c := by
    by_cases h : M.evalBExpr (M.cmdGuard c) val = true
    · right
      simp only [h, ↓reduceIte]
      exact (M.evalDist (M.cmdDist c) val).tsum_coe
    · left
      simp [h]
  init := M.initVal

@[simp]
theorem toMDP_init (M : SymbolicMDP V R BExpr Expr Cmd) : M.toMDP.init = M.initVal := by
  rfl

theorem toMDP_enabled_iff (M : SymbolicMDP V R BExpr Expr Cmd) (val : Val V R) (c : Cmd) :
    M.toMDP.Enabled val c ↔ M.CmdEnabled val c := by
  rw [MDP.enabled_iff]
  unfold toMDP CmdEnabled
  by_cases h : M.evalBExpr (M.cmdGuard c) val = true
  · simp [h, PMF.tsum_coe]
  · simp [h]

theorem toMDP_trans_of_enabled (M : SymbolicMDP V R BExpr Expr Cmd) {val : Val V R} {c : Cmd}
    (hc : M.CmdEnabled val c) (val' : Val V R) :
    M.toMDP.trans val c val' = M.evalDist (M.cmdDist c) val val' := by
  have h : M.evalBExpr (M.cmdGuard c) val = true := hc
  dsimp only [toMDP]
  simp [h]

theorem toMDP_trans_pos_iff (M : SymbolicMDP V R BExpr Expr Cmd) (val : Val V R) (c : Cmd)
    (val' : Val V R) :
    0 < M.toMDP.trans val c val' ↔
      M.CmdEnabled val c ∧ ∃ a ∈ (M.cmdDist c).support, M.evalAssign a val = val' := by
  by_cases hc : M.CmdEnabled val c
  · rw [M.toMDP_trans_of_enabled hc, evalDist]
    constructor
    · intro hpos
      have hmem : val' ∈ (PMF.map (fun a => M.evalAssign a val) (M.cmdDist c)).support :=
        (PMF.mem_support_iff _ _).mpr (ne_of_gt hpos)
      rw [PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨a, ha, heq⟩
      exact ⟨hc, a, ha, heq⟩
    · rintro ⟨_, a, ha, heq⟩
      have hmem : val' ∈ (PMF.map (fun a => M.evalAssign a val) (M.cmdDist c)).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, heq⟩
      exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hmem)
  · have hzero : M.toMDP.trans val c val' = 0 :=
      M.toMDP.trans_eq_zero_of_not_enabled (by rwa [M.toMDP_enabled_iff]) val'
    simp [hzero, hc]

/-- Extending the command set `𝒞₀` with the target command `(φ, δ_id)` (`main.tex:231`):
`none` represents the target command `(φ, δ_id)` and `some c` represents `c ∈ 𝒞₀`. -/
noncomputable def addTargetCmd (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    SymbolicMDP V R BExpr Expr (Option Cmd) where
  initVal := M.initVal
  evalBExpr := M.evalBExpr
  evalExpr := M.evalExpr
  idExpr := M.idExpr
  evalExpr_id := M.evalExpr_id
  cmdGuard
    | none => φ
    | some c => M.cmdGuard c
  cmdDist
    | none => PMF.pure M.idAssign
    | some c => M.cmdDist c

theorem addTargetCmd_initVal (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).initVal = M.initVal := by
  rfl

theorem addTargetCmd_evalBExpr (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).evalBExpr = M.evalBExpr := by
  rfl

theorem addTargetCmd_evalAssign (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).evalAssign = M.evalAssign := by
  rfl

theorem addTargetCmd_cmdGuard_none (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).cmdGuard none = φ := by
  rfl

theorem addTargetCmd_cmdGuard_some (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) (c : Cmd) :
    (M.addTargetCmd φ).cmdGuard (some c) = M.cmdGuard c := by
  rfl

theorem addTargetCmd_cmdDist_none (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).cmdDist none = PMF.pure M.idAssign := by
  rfl

theorem addTargetCmd_cmdDist_some (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) (c : Cmd) :
    (M.addTargetCmd φ).cmdDist (some c) = M.cmdDist c := by
  rfl

theorem addTargetCmd_targetStates (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).targetStates φ = M.targetStates φ := by
  rfl

theorem addTargetCmd_toMDP_trans_some (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr)
    (val : Val V R) (c : Cmd) (val' : Val V R) :
    (M.addTargetCmd φ).toMDP.trans val (some c) val' = M.toMDP.trans val c val' := by
  rfl

private def mapHistorySome (h : History (Val V R) Cmd) :
    History (Val V R) (Option Cmd) :=
  ⟨h.head, h.steps.map fun p => (some p.1, p.2)⟩

private theorem last_mapHistorySome (h : History (Val V R) Cmd) :
    (mapHistorySome h).last = h.last :=
  History.last_map_steps id some h

private theorem mapHistorySome_snoc (h : History (Val V R) Cmd) (c : Cmd) (s : Val V R) :
    mapHistorySome (h.snoc c s) = (mapHistorySome h).snoc (some c) s := by
  ext <;> simp [mapHistorySome]

private noncomputable def liftStrategyAddTarget (M : SymbolicMDP V R BExpr Expr Cmd)
    (φ : BExpr) (σ : M.toMDP.Strategy) : (M.addTargetCmd φ).toMDP.Strategy := by
  classical
  refine ⟨fun h =>
    if hφ : M.evalBExpr φ h.last = true then some none
    else if hopt : ∀ p ∈ h.steps, p.1.isSome then
      (σ.choose ⟨h.head, h.steps.filterMap fun p => p.1.map fun c => (c, p.2)⟩).map some
    else if hex : ∃ c, (M.addTargetCmd φ).toMDP.Enabled h.last c then some hex.choose
    else none, ?_, ?_⟩
  · intro h a ha
    by_cases hφ : M.evalBExpr φ h.last = true
    · rw [dite_eq_left_of_eq_true (eq_true hφ)] at ha
      cases ha
      rw [(M.addTargetCmd φ).toMDP_enabled_iff]
      exact hφ
    · rw [dite_eq_right_of_eq_false (eq_false hφ)] at ha
      by_cases hopt : ∀ p ∈ h.steps, p.1.isSome
      · rw [dite_eq_left_of_eq_true (eq_true hopt)] at ha
        cases hc : σ.choose ⟨h.head, h.steps.filterMap fun p => p.1.map fun c => (c, p.2)⟩ with
        | none => simp [hc] at ha
        | some c =>
          simp only [hc, Option.map_some, Option.some.injEq] at ha
          subst ha
          have hlast := History.last_filterMap_isSome h.head h.steps hopt
          have hen := σ.enabled_of_choose _ c hc
          rw [hlast, M.toMDP_enabled_iff] at hen
          rw [(M.addTargetCmd φ).toMDP_enabled_iff]
          exact hen
      · rw [dite_eq_right_of_eq_false (eq_false hopt)] at ha
        by_cases hex : ∃ c, (M.addTargetCmd φ).toMDP.Enabled h.last c
        · rw [dite_eq_left_of_eq_true (eq_true hex)] at ha
          cases ha
          exact hex.choose_spec
        · rw [dite_eq_right_of_eq_false (eq_false hex)] at ha
          cases ha
  · intro h hex
    by_cases hφ : M.evalBExpr φ h.last = true
    · rw [dite_eq_left_of_eq_true (eq_true hφ)]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false hφ)]
      by_cases hopt : ∀ p ∈ h.steps, p.1.isSome
      · rw [dite_eq_left_of_eq_true (eq_true hopt)]
        have hex0 : ∃ c, M.toMDP.Enabled h.last c := by
          rcases hex with ⟨oc, hoc⟩
          rw [(M.addTargetCmd φ).toMDP_enabled_iff] at hoc
          cases oc with
          | none => exact (hφ hoc).elim
          | some c => exact ⟨c, (M.toMDP_enabled_iff _ _).mpr hoc⟩
        have hlast := History.last_filterMap_isSome h.head h.steps hopt
        have hs := σ.isSome_of_exists_enabled _ (by rwa [hlast])
        cases hch : σ.choose _ with
        | none => simp [hch] at hs
        | some c => simp
      · rw [dite_eq_right_of_eq_false (eq_false hopt),
          dite_eq_left_of_eq_true (eq_true hex)]; rfl

private theorem reachProbWithin_liftStrategyAddTarget (M : SymbolicMDP V R BExpr Expr Cmd)
    (φ : BExpr) (σ : M.toMDP.Strategy) :
    ∀ (k : ℕ) (h : History (Val V R) Cmd),
      (M.addTargetCmd φ).toMDP.reachProbWithin (M.targetStates φ)
          (liftStrategyAddTarget M φ σ) k (mapHistorySome h) =
        M.toMDP.reachProbWithin (M.targetStates φ) σ k h
  | 0, h => by
    by_cases hh : h.last ∈ M.targetStates φ
    · have hh' : (mapHistorySome h).last ∈ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_of_mem _ 0 hh', MDP.reachProbWithin_of_mem _ 0 hh]
    · have hh' : (mapHistorySome h).last ∉ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_zero_of_not_mem _ hh', MDP.reachProbWithin_zero_of_not_mem _ hh]
  | k + 1, h => by
    by_cases hh : h.last ∈ M.targetStates φ
    · have hh' : (mapHistorySome h).last ∈ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_of_mem _ (k + 1) hh', MDP.reachProbWithin_of_mem _ (k + 1) hh]
    · have hh' : (mapHistorySome h).last ∉ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_succ_of_not_mem _ _ hh',
        MDP.reachProbWithin_succ_of_not_mem _ _ hh]
      have hφ : M.evalBExpr φ (mapHistorySome h).last ≠ true := by
        simpa [last_mapHistorySome, targetStates] using hh
      have hopt : ∀ p ∈ (mapHistorySome h).steps, p.1.isSome := by
        intro p hp
        simp only [mapHistorySome, List.mem_map] at hp
        rcases hp with ⟨q, _, rfl⟩
        rfl
      have hch : (liftStrategyAddTarget M φ σ).choose (mapHistorySome h) =
          (σ.choose h).map some := by
        unfold liftStrategyAddTarget
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hφ), dite_eq_left_of_eq_true (eq_true hopt)]
        simp [mapHistorySome]
      rw [hch]
      cases σ.choose h with
      | none => rfl
      | some c =>
        simp only [Option.map_some, last_mapHistorySome]
        refine tsum_congr fun s' => ?_
        rw [← mapHistorySome_snoc, reachProbWithin_liftStrategyAddTarget M φ σ k (h.snoc c s'),
          M.addTargetCmd_toMDP_trans_some]

private noncomputable def dropStrategyAddTarget (M : SymbolicMDP V R BExpr Expr Cmd)
    (φ : BExpr) (σ : (M.addTargetCmd φ).toMDP.Strategy) : M.toMDP.Strategy := by
  classical
  refine ⟨fun h =>
    if hφ : M.evalBExpr φ h.last = true then
      if hex : ∃ c, M.toMDP.Enabled h.last c then some hex.choose else none
    else match σ.choose (mapHistorySome h) with
      | some (some c) => some c
      | _ => none, ?_, ?_⟩
  · intro h c hc
    by_cases hφ : M.evalBExpr φ h.last = true
    · rw [dite_eq_left_of_eq_true (eq_true hφ)] at hc
      by_cases hex : ∃ b, M.toMDP.Enabled h.last b
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hc
        cases hc
        exact hex.choose_spec
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hc
        cases hc
    · rw [dite_eq_right_of_eq_false (eq_false hφ)] at hc
      cases hch : σ.choose (mapHistorySome h) with
      | none => simp [hch] at hc
      | some oc =>
        cases oc with
        | none => simp [hch] at hc
        | some c' =>
          simp only [hch, Option.some.injEq] at hc
          subst hc
          have hen := σ.enabled_of_choose (mapHistorySome h) (some c') hch
          rw [last_mapHistorySome, (M.addTargetCmd φ).toMDP_enabled_iff] at hen
          exact (M.toMDP_enabled_iff _ _).mpr hen
  · intro h hex
    by_cases hφ : M.evalBExpr φ h.last = true
    · rw [dite_eq_left_of_eq_true (eq_true hφ), dite_eq_left_of_eq_true (eq_true hex)]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false hφ)]
      have hex' : ∃ oc, (M.addTargetCmd φ).toMDP.Enabled (mapHistorySome h).last oc := by
        rcases hex with ⟨c, hc⟩
        rw [M.toMDP_enabled_iff] at hc
        exact ⟨some c, by
          rw [last_mapHistorySome, (M.addTargetCmd φ).toMDP_enabled_iff]
          exact hc⟩
      have hsome := σ.isSome_of_exists_enabled (mapHistorySome h) hex'
      cases hch : σ.choose (mapHistorySome h) with
      | none => simp [hch] at hsome
      | some oc =>
        cases oc with
        | none =>
          have hen := σ.enabled_of_choose (mapHistorySome h) none hch
          rw [last_mapHistorySome, (M.addTargetCmd φ).toMDP_enabled_iff] at hen
          exact (hφ hen).elim
        | some c => rfl

private theorem reachProbWithin_dropStrategyAddTarget (M : SymbolicMDP V R BExpr Expr Cmd)
    (φ : BExpr) (σ : (M.addTargetCmd φ).toMDP.Strategy) :
    ∀ (k : ℕ) (h : History (Val V R) Cmd),
      M.toMDP.reachProbWithin (M.targetStates φ) (dropStrategyAddTarget M φ σ) k h =
        (M.addTargetCmd φ).toMDP.reachProbWithin (M.targetStates φ) σ k (mapHistorySome h)
  | 0, h => by
    by_cases hh : h.last ∈ M.targetStates φ
    · have hh' : (mapHistorySome h).last ∈ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_of_mem _ 0 hh, MDP.reachProbWithin_of_mem _ 0 hh']
    · have hh' : (mapHistorySome h).last ∉ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_zero_of_not_mem _ hh, MDP.reachProbWithin_zero_of_not_mem _ hh']
  | k + 1, h => by
    by_cases hh : h.last ∈ M.targetStates φ
    · have hh' : (mapHistorySome h).last ∈ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_of_mem _ (k + 1) hh, MDP.reachProbWithin_of_mem _ (k + 1) hh']
    · have hh' : (mapHistorySome h).last ∉ M.targetStates φ := by
        simpa [last_mapHistorySome] using hh
      rw [MDP.reachProbWithin_succ_of_not_mem _ _ hh,
        MDP.reachProbWithin_succ_of_not_mem _ _ hh']
      have hφ : M.evalBExpr φ h.last ≠ true := hh
      have hch_eq : (dropStrategyAddTarget M φ σ).choose h =
          match σ.choose (mapHistorySome h) with
          | some (some c) => some c
          | _ => none := by
        unfold dropStrategyAddTarget
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hφ)]
      rw [hch_eq]
      cases hch : σ.choose (mapHistorySome h) with
      | none => rfl
      | some oc =>
        cases oc with
        | none =>
          have hen := σ.enabled_of_choose (mapHistorySome h) none hch
          rw [last_mapHistorySome, (M.addTargetCmd φ).toMDP_enabled_iff] at hen
          exact (hφ hen).elim
        | some c =>
          simp only [last_mapHistorySome]
          refine tsum_congr fun s' => ?_
          rw [reachProbWithin_dropStrategyAddTarget M φ σ k (h.snoc c s'),
            mapHistorySome_snoc, M.addTargetCmd_toMDP_trans_some]

/-- Extending a symbolic MDP by the target command `(φ, δ_id)` preserves maximal reachability
probability (`main.tex:231`). -/
theorem maxReachProb_addTargetCmd (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).toMDP.maxReachProb (M.targetStates φ) =
      M.toMDP.maxReachProb (M.targetStates φ) := by
  apply le_antisymm
  · rw [MDP.maxReachProb_le_iff]
    intro σ
    refine le_trans ?_ (M.toMDP.le_maxReachProb _ (dropStrategyAddTarget M φ σ))
    rw [MDP.reachProb_le_iff]
    intro k
    have heq := reachProbWithin_dropStrategyAddTarget M φ σ k (History.init M.initVal)
    exact le_trans (le_of_eq heq.symm) (M.toMDP.le_reachProb _ _ k)
  · rw [MDP.maxReachProb_le_iff]
    intro σ
    refine le_trans ?_ ((M.addTargetCmd φ).toMDP.le_maxReachProb _ (liftStrategyAddTarget M φ σ))
    rw [MDP.reachProb_le_iff]
    intro k
    have heq := reachProbWithin_liftStrategyAddTarget M φ σ k (History.init M.initVal)
    exact le_trans (le_of_eq heq.symm) ((M.addTargetCmd φ).toMDP.le_reachProb _ _ k)

/-- Extending a symbolic MDP by the target command `(φ, δ_id)` preserves minimal reachability
probability (`main.tex:231`). -/
theorem minReachProb_addTargetCmd (M : SymbolicMDP V R BExpr Expr Cmd) (φ : BExpr) :
    (M.addTargetCmd φ).toMDP.minReachProb (M.targetStates φ) =
      M.toMDP.minReachProb (M.targetStates φ) := by
  apply le_antisymm
  · rw [MDP.le_minReachProb_iff]
    intro σ
    refine le_trans ((M.addTargetCmd φ).toMDP.minReachProb_le _ (liftStrategyAddTarget M φ σ)) ?_
    rw [MDP.reachProb_le_iff]
    intro k
    have heq := reachProbWithin_liftStrategyAddTarget M φ σ k (History.init M.initVal)
    exact le_trans (le_of_eq heq) (M.toMDP.le_reachProb _ _ k)
  · rw [MDP.le_minReachProb_iff]
    intro σ
    refine le_trans (M.toMDP.minReachProb_le _ (dropStrategyAddTarget M φ σ)) ?_
    rw [MDP.reachProb_le_iff]
    intro k
    have heq := reachProbWithin_dropStrategyAddTarget M φ σ k (History.init M.initVal)
    exact le_trans (le_of_eq heq) ((M.addTargetCmd φ).toMDP.le_reachProb _ _ k)

/-- State type of the assignment-labeled MDP `M'` (`main.tex:468`, `main.tex:484`):
pairs `(s, some a)` carrying the last applied assignment `a`, with initial state
`(s₀, none)`. -/
abbrev AssignState (V : Type*) (R : V → Type*) (Expr : V → Type*) :=
  Val V R × Option (Assignment V Expr)

private theorem tsum_option_elim_zero {α : Type*} (g : α → ℝ≥0∞) :
    (∑' oa : Option α, Option.elim oa 0 g) = ∑' a : α, g a := by
  refine tsum_eq_tsum_of_ne_zero_bij (i := fun a : Function.support g => some a.1) ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (Option.some.inj h)
  · intro oa hoa
    cases oa with
    | none => exact False.elim (hoa rfl)
    | some a => exact ⟨⟨a, hoa⟩, rfl⟩
  · intro x
    rfl

/-- The assignment-labeled MDP `M'` associated to a symbolic MDP `M` (`main.tex:468`). -/
noncomputable def assignMDP (M : SymbolicMDP V R BExpr Expr Cmd) :
    MDP (AssignState V R Expr) Cmd where
  trans p c q := by
    classical
    exact if M.evalBExpr (M.cmdGuard c) p.1 = true then
      Option.elim q.2 0 fun a => if q.1 = M.evalAssign a p.1 then M.cmdDist c a else 0
    else 0
  sum_eq_zero_or_one p c := by
    classical
    by_cases h : M.evalBExpr (M.cmdGuard c) p.1 = true
    · right
      simp only [h, ↓reduceIte]
      have htsum :
          (∑' q : AssignState V R Expr,
            Option.elim q.2 (0 : ℝ≥0∞) fun a =>
              if q.1 = M.evalAssign a p.1 then M.cmdDist c a else 0) =
          ∑' a : Assignment V Expr, M.cmdDist c a := by
        rw [tsum_prod', tsum_comm]
        have hstep : (∑' oa : Option (Assignment V Expr),
            ∑' s' : Val V R,
              Option.elim oa (0 : ℝ≥0∞) fun a =>
                if s' = M.evalAssign a p.1 then M.cmdDist c a else 0) =
            ∑' oa : Option (Assignment V Expr), Option.elim oa 0 (fun a => M.cmdDist c a) := by
          refine tsum_congr fun oa => ?_
          cases oa with
          | none => simp
          | some a => simp
        rw [hstep, tsum_option_elim_zero]
      rw [htsum, (M.cmdDist c).tsum_coe]
    · left
      simp [h]
  init := (M.initVal, none)

@[simp]
theorem assignMDP_init (M : SymbolicMDP V R BExpr Expr Cmd) :
    M.assignMDP.init = (M.initVal, none) := by
  rfl

/-- Target state set in the assignment-labeled MDP `M'`: depends only on the valuation. -/
def assignTargetStates (_M : SymbolicMDP V R BExpr Expr Cmd) (E : Set (Val V R)) :
    Set (AssignState V R Expr) :=
  { p | p.1 ∈ E }

theorem mem_assignTargetStates_iff (M : SymbolicMDP V R BExpr Expr Cmd) (E : Set (Val V R))
    (p : AssignState V R Expr) :
    p ∈ M.assignTargetStates E ↔ p.1 ∈ E :=
  Iff.rfl

theorem assignMDP_enabled_iff (M : SymbolicMDP V R BExpr Expr Cmd)
    (p : AssignState V R Expr) (c : Cmd) :
    M.assignMDP.Enabled p c ↔ M.CmdEnabled p.1 c := by
  rw [MDP.enabled_iff]
  unfold assignMDP CmdEnabled
  by_cases h : M.evalBExpr (M.cmdGuard c) p.1 = true
  · simp only [h, ↓reduceIte, iff_true]
    have h01 := M.assignMDP.sum_eq_zero_or_one p c
    dsimp only [assignMDP] at h01
    simp only [h, ↓reduceIte] at h01
    rcases h01 with hzero | hone
    · exfalso
      have htsum : (∑' a : Assignment V Expr, M.cmdDist c a) = 0 := by
        rw [tsum_eq_zero_iff]
        intro a
        have hq := (tsum_eq_zero_iff.mp hzero) (M.evalAssign a p.1, some a)
        simpa using hq
      rw [(M.cmdDist c).tsum_coe] at htsum
      exact one_ne_zero htsum
    · exact hone
  · simp [h]

theorem tsum_assignMDP_trans_mul (M : SymbolicMDP V R BExpr Expr Cmd)
    {p : AssignState V R Expr} {c : Cmd} (hc : M.CmdEnabled p.1 c)
    (f : AssignState V R Expr → ℝ≥0∞) :
    (∑' q, M.assignMDP.trans p c q * f q) =
      ∑' a : Assignment V Expr, M.cmdDist c a * f (M.evalAssign a p.1, some a) := by
  classical
  have hguard : M.evalBExpr (M.cmdGuard c) p.1 = true := hc
  dsimp only [assignMDP]
  simp only [hguard, ↓reduceIte]
  rw [tsum_prod', tsum_comm]
  have hstep : (∑' oa : Option (Assignment V Expr),
      ∑' s' : Val V R,
        (Option.elim oa (0 : ℝ≥0∞) fun a =>
          if s' = M.evalAssign a p.1 then M.cmdDist c a else 0) * f (s', oa)) =
      ∑' oa : Option (Assignment V Expr),
        Option.elim oa 0 fun a => M.cmdDist c a * f (M.evalAssign a p.1, some a) := by
    refine tsum_congr fun oa => ?_
    cases oa with
    | none => simp
    | some a =>
      simp only [Option.elim_some]
      have hite : ∀ s' : Val V R,
          (if s' = M.evalAssign a p.1 then M.cmdDist c a else 0) * f (s', some a) =
            if s' = M.evalAssign a p.1 then M.cmdDist c a * f (M.evalAssign a p.1, some a)
            else 0 := by
        intro s'
        split_ifs with hEq
        · subst hEq; rfl
        · simp
      simp_rw [hite, tsum_ite_eq]
  rw [hstep, tsum_option_elim_zero]

theorem tsum_toMDP_trans_mul (M : SymbolicMDP V R BExpr Expr Cmd)
    {s : Val V R} {c : Cmd} (hc : M.CmdEnabled s c) (f : Val V R → ℝ≥0∞) :
    (∑' s', M.toMDP.trans s c s' * f s') =
      ∑' a : Assignment V Expr, M.cmdDist c a * f (M.evalAssign a s) := by
  classical
  have hcongr : ∀ s', M.toMDP.trans s c s' * f s' =
      (∑' a, if s' = M.evalAssign a s then M.cmdDist c a else 0) * f s' := by
    intro s'
    rw [M.toMDP_trans_of_enabled hc s', evalDist, PMF.map_apply]
  simp_rw [hcongr, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  have hite : ∀ s' : Val V R,
      (if s' = M.evalAssign a s then M.cmdDist c a else 0) * f s' =
        if s' = M.evalAssign a s then M.cmdDist c a * f (M.evalAssign a s) else 0 := by
    intro s'
    split_ifs with hEq
    · subst hEq; rfl
    · simp
  simp_rw [hite, tsum_ite_eq]

theorem optReachProbWithin_assignMDP (M : SymbolicMDP V R BExpr Expr Cmd) (E : Set (Val V R)) :
    ∀ (k : ℕ) (p : AssignState V R Expr),
      M.assignMDP.optReachProbWithin (M.assignTargetStates E) k p =
        M.toMDP.optReachProbWithin E k p.1
  | 0, p => by
    by_cases hp : p.1 ∈ E
    · have hp' : p ∈ M.assignTargetStates E := hp
      rw [MDP.optReachProbWithin_of_mem 0 hp', MDP.optReachProbWithin_of_mem 0 hp]
    · have hp' : p ∉ M.assignTargetStates E := hp
      rw [MDP.optReachProbWithin_zero_of_not_mem hp', MDP.optReachProbWithin_zero_of_not_mem hp]
  | k + 1, p => by
    by_cases hp : p.1 ∈ E
    · have hp' : p ∈ M.assignTargetStates E := hp
      rw [MDP.optReachProbWithin_of_mem (k + 1) hp', MDP.optReachProbWithin_of_mem (k + 1) hp]
    · have hp' : p ∉ M.assignTargetStates E := hp
      rw [MDP.optReachProbWithin_succ_of_not_mem k hp',
        MDP.optReachProbWithin_succ_of_not_mem k hp]
      refine iSup_congr fun c => ?_
      have heq : M.assignMDP.Enabled p c ↔ M.toMDP.Enabled p.1 c := by
        rw [M.assignMDP_enabled_iff, M.toMDP_enabled_iff]
      apply le_antisymm
      · refine iSup_le fun hc => le_iSup_of_le (heq.mp hc) ?_
        have hcmd : M.CmdEnabled p.1 c := (M.assignMDP_enabled_iff p c).mp hc
        rw [M.tsum_assignMDP_trans_mul hcmd, M.tsum_toMDP_trans_mul hcmd]
        refine le_of_eq (tsum_congr fun a => ?_)
        rw [optReachProbWithin_assignMDP M E k (M.evalAssign a p.1, some a)]
      · refine iSup_le fun hc => le_iSup_of_le (heq.mpr hc) ?_
        have hcmd : M.CmdEnabled p.1 c := (M.toMDP_enabled_iff p.1 c).mp hc
        rw [M.tsum_assignMDP_trans_mul hcmd, M.tsum_toMDP_trans_mul hcmd]
        refine le_of_eq (tsum_congr fun a => ?_)
        rw [optReachProbWithin_assignMDP M E k (M.evalAssign a p.1, some a)]

/-- Bisimulation equivalence for maximal reachability probability between `M'` and `M`
(`main.tex:468`, `main.tex:492`). -/
theorem maxReachProbFrom_assignMDP (M : SymbolicMDP V R BExpr Expr Cmd) (E : Set (Val V R))
    (p : AssignState V R Expr) :
    M.assignMDP.maxReachProbFrom (M.assignTargetStates E) p =
      M.toMDP.maxReachProbFrom E p.1 := by
  rw [MDP.maxReachProbFrom_eq_iSup_optReachProbWithin,
    MDP.maxReachProbFrom_eq_iSup_optReachProbWithin]
  exact iSup_congr fun k => M.optReachProbWithin_assignMDP E k p

/-- Maximal reachability probability in `M'` equals that in `M` (`main.tex:468`). -/
theorem maxReachProb_assignMDP (M : SymbolicMDP V R BExpr Expr Cmd) (E : Set (Val V R)) :
    M.assignMDP.maxReachProb (M.assignTargetStates E) = M.toMDP.maxReachProb E := by
  rw [MDP.maxReachProb_eq_maxReachProbFrom, MDP.maxReachProb_eq_maxReachProbFrom]
  exact M.maxReachProbFrom_assignMDP E (M.initVal, none)

private def forgetAssignHistory (h : History (AssignState V R Expr) Cmd) :
    History (Val V R) Cmd :=
  ⟨h.head.1, h.steps.map fun p => (p.1, p.2.1)⟩

private theorem last_forgetAssignHistory (h : History (AssignState V R Expr) Cmd) :
    (forgetAssignHistory h).last = h.last.1 :=
  History.last_map_steps Prod.fst id h

private theorem forgetAssignHistory_snoc (h : History (AssignState V R Expr) Cmd)
    (c : Cmd) (q : AssignState V R Expr) :
    forgetAssignHistory (h.snoc c q) = (forgetAssignHistory h).snoc c q.1 := by
  ext <;> simp [forgetAssignHistory]

private def liftStrategyAssign (M : SymbolicMDP V R BExpr Expr Cmd)
    (σ : M.toMDP.Strategy) : M.assignMDP.Strategy where
  choose h := σ.choose (forgetAssignHistory h)
  enabled_of_choose h c hc := by
    have hen := σ.enabled_of_choose (forgetAssignHistory h) c hc
    rw [last_forgetAssignHistory, M.toMDP_enabled_iff] at hen
    exact (M.assignMDP_enabled_iff _ _).mpr hen
  isSome_of_exists_enabled h hex := by
    apply σ.isSome_of_exists_enabled (forgetAssignHistory h)
    rcases hex with ⟨c, hc⟩
    rw [M.assignMDP_enabled_iff] at hc
    exact ⟨c, by rw [last_forgetAssignHistory, M.toMDP_enabled_iff]; exact hc⟩

private theorem reachProbWithin_liftStrategyAssign (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ : M.toMDP.Strategy) :
    ∀ (k : ℕ) (h : History (AssignState V R Expr) Cmd),
      M.assignMDP.reachProbWithin (M.assignTargetStates E) (liftStrategyAssign M σ) k h =
        M.toMDP.reachProbWithin E σ k (forgetAssignHistory h)
  | 0, h => by
    by_cases hh : h.last.1 ∈ E
    · have hh' : h.last ∈ M.assignTargetStates E := hh
      have hhf : (forgetAssignHistory h).last ∈ E := by simpa [last_forgetAssignHistory] using hh
      rw [MDP.reachProbWithin_of_mem _ 0 hh', MDP.reachProbWithin_of_mem _ 0 hhf]
    · have hh' : h.last ∉ M.assignTargetStates E := hh
      have hhf : (forgetAssignHistory h).last ∉ E := by simpa [last_forgetAssignHistory] using hh
      rw [MDP.reachProbWithin_zero_of_not_mem _ hh', MDP.reachProbWithin_zero_of_not_mem _ hhf]
  | k + 1, h => by
    by_cases hh : h.last.1 ∈ E
    · have hh' : h.last ∈ M.assignTargetStates E := hh
      have hhf : (forgetAssignHistory h).last ∈ E := by simpa [last_forgetAssignHistory] using hh
      rw [MDP.reachProbWithin_of_mem _ (k + 1) hh', MDP.reachProbWithin_of_mem _ (k + 1) hhf]
    · have hh' : h.last ∉ M.assignTargetStates E := hh
      have hhf : (forgetAssignHistory h).last ∉ E := by simpa [last_forgetAssignHistory] using hh
      rw [MDP.reachProbWithin_succ_of_not_mem _ _ hh',
        MDP.reachProbWithin_succ_of_not_mem _ _ hhf]
      have hch_eq : (liftStrategyAssign M σ).choose h = σ.choose (forgetAssignHistory h) := rfl
      rw [hch_eq]
      cases hch : σ.choose (forgetAssignHistory h) with
      | none => rfl
      | some c =>
        dsimp only
        have hcmd : M.CmdEnabled h.last.1 c := by
          have hen := σ.enabled_of_choose (forgetAssignHistory h) c hch
          rwa [last_forgetAssignHistory, M.toMDP_enabled_iff] at hen
        rw [last_forgetAssignHistory, M.tsum_assignMDP_trans_mul hcmd,
          M.tsum_toMDP_trans_mul hcmd]
        refine tsum_congr fun a => ?_
        rw [reachProbWithin_liftStrategyAssign M E σ k (h.snoc c (M.evalAssign a h.last.1, some a)),
          forgetAssignHistory_snoc]

private theorem exists_lt_iInf_add {α : Type*} {A : Set α} (W : α → ℝ≥0∞) {δ : ℝ≥0∞}
    (hA : A.Nonempty) (hW : ∀ a ∈ A, W a ≤ 1) (hδ : 0 < δ) :
    ∃ a ∈ A, W a < (⨅ b ∈ A, W b) + δ := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hfin : (⨅ b ∈ A, W b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (biInf_le W ha₀) (hW a₀ ha₀))
  have hlt : (⨅ b ∈ A, W b) < (⨅ b ∈ A, W b) + δ := ENNReal.lt_add_right hfin (ne_of_gt hδ)
  have hsub : (⨅ b ∈ A, W b) = ⨅ x : { b // b ∈ A }, W x.1 := by
    rw [iInf_subtype']
  rw [hsub] at hlt
  have : Nonempty { b // b ∈ A } := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨⟨a, ha⟩, hWa⟩ := iInf_lt_iff.mp hlt
  exact ⟨a, ha, by rwa [hsub]⟩

private noncomputable def approxLiftHistoryRev (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε) (s₀ : Val V R) :
    List (Cmd × Val V R) → History (AssignState V R Expr) Cmd
  | [] => History.init (s₀, none)
  | (c, s') :: revPref => by
    classical
    let h' := approxLiftHistoryRev M E σ' ε hε s₀ revPref
    let δ : ℝ≥0∞ := ε / (2 : ℝ≥0∞) ^ (revPref.length + 1)
    let W : Assignment V Expr → ℝ≥0∞ := fun a =>
      M.assignMDP.reachProbFrom (M.assignTargetStates E) σ' (h'.snoc c (s', some a))
    let A := { a : Assignment V Expr | a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' }
    exact if hA : A.Nonempty then
      have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε, ENNReal.pow_ne_top (by simp)⟩
      have hex := exists_lt_iInf_add W hA
        (fun a _ => M.assignMDP.reachProbFrom_le_one _ _ _) hδ
      h'.snoc c (s', some hex.choose)
    else h'.snoc c (s', none)

private noncomputable def approxLiftHistory (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε)
    (h : History (Val V R) Cmd) : History (AssignState V R Expr) Cmd :=
  approxLiftHistoryRev M E σ' ε hε h.head h.steps.reverse

private theorem approxLiftHistory_init (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε) (s₀ : Val V R) :
    approxLiftHistory M E σ' ε hε (History.init s₀) = History.init (s₀, none) := by
  rfl

private theorem approxLiftHistory_snoc_spec (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε)
    (h : History (Val V R) Cmd) (c : Cmd) (s' : Val V R) :
    let h' := approxLiftHistory M E σ' ε hε h
    let hNext := approxLiftHistory M E σ' ε hε (h.snoc c s')
    hNext.last.1 = s' ∧
      (∀ a ∈ (M.cmdDist c).support, M.evalAssign a h'.last.1 = s' →
        M.assignMDP.reachProbFrom (M.assignTargetStates E) σ' hNext ≤
          (⨅ b ∈ { a : Assignment V Expr |
              a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' },
            M.assignMDP.reachProbFrom (M.assignTargetStates E) σ' (h'.snoc c (s', some b))) +
            ε / (2 : ℝ≥0∞) ^ (h.steps.length + 1)) := by
  classical
  dsimp only [approxLiftHistory]
  rw [History.head_snoc, History.steps_snoc,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  set h' := approxLiftHistoryRev M E σ' ε hε h.head h.steps.reverse
  set W : Assignment V Expr → ℝ≥0∞ := fun b =>
    M.assignMDP.reachProbFrom (M.assignTargetStates E) σ' (h'.snoc c (s', some b))
  set A := { a : Assignment V Expr | a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' }
  have hδ : 0 < ε / (2 : ℝ≥0∞) ^ (h.steps.reverse.length + 1) :=
    ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε, ENNReal.pow_ne_top (by simp)⟩
  have hstep :
      approxLiftHistoryRev M E σ' ε hε h.head ((c, s') :: h.steps.reverse) =
        if hA : A.Nonempty then
          h'.snoc c (s', some (exists_lt_iInf_add W hA
            (fun b _ => M.assignMDP.reachProbFrom_le_one _ _ _) hδ).choose)
        else h'.snoc c (s', none) := rfl
  rw [hstep]
  constructor
  · split_ifs <;> simp
  · intro a ha heq
    have hA : A.Nonempty := ⟨a, ha, heq⟩
    rw [dite_eq_left_of_eq_true (eq_true hA)]
    have hex := exists_lt_iInf_add W hA
      (fun b _ => M.assignMDP.reachProbFrom_le_one _ _ _) hδ
    have hle := le_of_lt hex.choose_spec.2
    simpa [W, A, List.length_reverse] using hle

private theorem approxLiftHistory_last (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε)
    (h : History (Val V R) Cmd) :
    (approxLiftHistory M E σ' ε hε h).last.1 = h.last := by
  rcases h with ⟨s₀, steps⟩
  induction steps using List.reverseRecOn with
  | nil =>
    rw [History.last_mk_nil]
    have h0 := congrArg (fun x => x.last.1) (approxLiftHistory_init M E σ' ε hε s₀)
    have hmk : History.mk (Act := Cmd) s₀ [] = History.init s₀ := by ext <;> simp
    rw [hmk]
    simpa using h0
  | append_singleton l p _ =>
    rcases p with ⟨c, s'⟩
    have hspec := (approxLiftHistory_snoc_spec M E σ' ε hε ⟨s₀, l⟩ c s').1
    have hsnoc_last : (History.mk s₀ (l ++ [(c, s')])).last = s' :=
      History.last_snoc ⟨s₀, l⟩ c s'
    rw [hsnoc_last]
    exact hspec

private noncomputable def approxDropStrategy (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε) :
    M.toMDP.Strategy where
  choose h := σ'.choose (approxLiftHistory M E σ' ε hε h)
  enabled_of_choose h c hc := by
    have hen := σ'.enabled_of_choose (approxLiftHistory M E σ' ε hε h) c hc
    rw [M.assignMDP_enabled_iff, approxLiftHistory_last] at hen
    exact (M.toMDP_enabled_iff _ _).mpr hen
  isSome_of_exists_enabled h hex := by
    apply σ'.isSome_of_exists_enabled (approxLiftHistory M E σ' ε hε h)
    rcases hex with ⟨c, hc⟩
    rw [M.toMDP_enabled_iff] at hc
    exact ⟨c, by rw [M.assignMDP_enabled_iff, approxLiftHistory_last]; exact hc⟩

private theorem reachProbWithin_approxDropStrategy_le (M : SymbolicMDP V R BExpr Expr Cmd)
    (E : Set (Val V R)) (σ' : M.assignMDP.Strategy) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ (k : ℕ) (h : History (Val V R) Cmd),
      M.toMDP.reachProbWithin E (approxDropStrategy M E σ' ε hε) k h ≤
        M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
          (approxLiftHistory M E σ' ε hε h) +
          ε / (2 : ℝ≥0∞) ^ h.steps.length
  | 0, h => by
    have hlast := approxLiftHistory_last M E σ' ε hε h
    by_cases hh : h.last ∈ E
    · have hh' : (approxLiftHistory M E σ' ε hε h).last ∈
          M.assignTargetStates E := by simpa [assignTargetStates, hlast] using hh
      rw [MDP.reachProbWithin_of_mem _ 0 hh, MDP.reachProbFrom_of_mem _ hh']
      exact le_self_add
    · rw [MDP.reachProbWithin_zero_of_not_mem _ hh]; exact zero_le
  | k + 1, h => by
    classical
    have hlast := approxLiftHistory_last M E σ' ε hε h
    by_cases hh : h.last ∈ E
    · have hh' : (approxLiftHistory M E σ' ε hε h).last ∈
          M.assignTargetStates E := by simpa [assignTargetStates, hlast] using hh
      rw [MDP.reachProbWithin_of_mem _ (k + 1) hh, MDP.reachProbFrom_of_mem _ hh']
      exact le_self_add
    · have hh' : (approxLiftHistory M E σ' ε hε h).last ∉
          M.assignTargetStates E := by simpa [assignTargetStates, hlast] using hh
      rw [MDP.reachProbWithin_succ_of_not_mem _ _ hh,
        MDP.reachProbFrom_eq_of_not_mem _ hh']
      set h' := approxLiftHistory M E σ' ε hε h
      have hch_eq : (approxDropStrategy M E σ' ε hε).choose h = σ'.choose h' := rfl
      rw [hch_eq]
      cases hch : σ'.choose h' with
      | none => exact zero_le
      | some c =>
        dsimp only
        have hcmd : M.CmdEnabled h.last c := by
          have hen := σ'.enabled_of_choose h' c hch
          rwa [M.assignMDP_enabled_iff, hlast] at hen
        have hcmd' : M.CmdEnabled h'.last.1 c := by rwa [hlast]
        rw [M.tsum_assignMDP_trans_mul hcmd']
        set W : Assignment V Expr → ℝ≥0∞ := fun a =>
          M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
            (h'.snoc c (M.evalAssign a h'.last.1, some a))
        set δ : ℝ≥0∞ := ε / (2 : ℝ≥0∞) ^ (h.steps.length + 1)
        have hterm : ∀ s' : Val V R,
            M.toMDP.trans h.last c s' *
              M.toMDP.reachProbWithin E (approxDropStrategy M E σ' ε hε) k (h.snoc c s') ≤
              (∑' a : Assignment V Expr,
                if s' = M.evalAssign a h.last then M.cmdDist c a * W a else 0) +
              M.toMDP.trans h.last c s' * (δ + δ) := by
          intro s'
          by_cases hpos : M.toMDP.trans h.last c s' = 0
          · simp [hpos]
          · have hih := reachProbWithin_approxDropStrategy_le M E σ' ε hε k (h.snoc c s')
            have hmem : ∃ a ∈ (M.cmdDist c).support, M.evalAssign a h.last = s' :=
              ((M.toMDP_trans_pos_iff h.last c s').mp (pos_iff_ne_zero.mpr hpos)).2
            rcases hmem with ⟨a₀, ha₀, heq₀⟩
            have heq₀' : M.evalAssign a₀ h'.last.1 = s' := by rwa [hlast]
            have hspec := (approxLiftHistory_snoc_spec M E σ' ε hε h c s').2 a₀ ha₀ heq₀'
            have hlen : (h.snoc c s').steps.length = h.steps.length + 1 := by simp
            rw [hlen] at hih
            have hcomb :
                M.toMDP.reachProbWithin E (approxDropStrategy M E σ' ε hε) k (h.snoc c s') ≤
                (⨅ b ∈ { a : Assignment V Expr |
                    a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' },
                  M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
                    (h'.snoc c (s', some b))) + (δ + δ) := by
              calc
                M.toMDP.reachProbWithin E (approxDropStrategy M E σ' ε hε) k (h.snoc c s')
                    ≤ M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
                        (approxLiftHistory M E σ' ε hε (h.snoc c s')) + δ := hih
                _ ≤ ((⨅ b ∈ { a : Assignment V Expr |
                        a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' },
                      M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
                        (h'.snoc c (s', some b))) + δ) + δ :=
                      add_le_add hspec le_rfl
                _ = _ := add_assoc _ _ _
            calc
              M.toMDP.trans h.last c s' *
                  M.toMDP.reachProbWithin E (approxDropStrategy M E σ' ε hε) k (h.snoc c s')
                  ≤ M.toMDP.trans h.last c s' *
                      ((⨅ b ∈ { a : Assignment V Expr |
                          a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' },
                        M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
                          (h'.snoc c (s', some b))) + (δ + δ)) :=
                    mul_le_mul' le_rfl hcomb
              _ = M.toMDP.trans h.last c s' *
                    (⨅ b ∈ { a : Assignment V Expr |
                        a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' },
                      M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
                        (h'.snoc c (s', some b))) +
                    M.toMDP.trans h.last c s' * (δ + δ) :=
                  mul_add _ _ _
              _ ≤ (∑' a : Assignment V Expr,
                    if s' = M.evalAssign a h.last then M.cmdDist c a * W a else 0) +
                    M.toMDP.trans h.last c s' * (δ + δ) := by
                  refine add_le_add ?_ le_rfl
                  rw [M.toMDP_trans_of_enabled hcmd s', evalDist, PMF.map_apply,
                    ← ENNReal.tsum_mul_right]
                  refine tsum_le_tsum fun a => ?_
                  split_ifs with hEq
                  · by_cases hda : M.cmdDist c a = 0
                    · simp [hda]
                    · refine mul_le_mul' le_rfl ?_
                      have ha_mem : a ∈ { a : Assignment V Expr |
                          a ∈ (M.cmdDist c).support ∧ M.evalAssign a h'.last.1 = s' } :=
                        ⟨(PMF.mem_support_iff _ _).mpr hda, by rw [hlast, hEq]⟩
                      have hle := biInf_le
                        (fun b => M.assignMDP.reachProbFrom (M.assignTargetStates E) σ'
                          (h'.snoc c (s', some b))) ha_mem
                      simpa [W, hlast, hEq] using hle
                  · simp
        have hsum_W :
            (∑' s' : Val V R, ∑' a : Assignment V Expr,
              if s' = M.evalAssign a h.last then M.cmdDist c a * W a else 0) =
            ∑' a : Assignment V Expr, M.cmdDist c a * W a := by
          rw [tsum_comm]
          refine tsum_congr fun a => ?_
          rw [tsum_ite_eq]
        have hδ_add : δ + δ = ε / (2 : ℝ≥0∞) ^ h.steps.length := by
          dsimp only [δ]
          rw [← ENNReal.add_div, ← two_mul, pow_succ',
            ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
        calc
          ∑' s', M.toMDP.trans h.last c s' *
              M.toMDP.reachProbWithin E (approxDropStrategy M E σ' ε hε) k (h.snoc c s')
              ≤ ∑' s', ((∑' a : Assignment V Expr,
                  if s' = M.evalAssign a h.last then M.cmdDist c a * W a else 0) +
                  M.toMDP.trans h.last c s' * (δ + δ)) :=
                tsum_le_tsum hterm
          _ = (∑' s', ∑' a : Assignment V Expr,
                  if s' = M.evalAssign a h.last then M.cmdDist c a * W a else 0) +
                ∑' s', M.toMDP.trans h.last c s' * (δ + δ) :=
                tsum_add
          _ = (∑' a : Assignment V Expr, M.cmdDist c a * W a) +
                (∑' s', M.toMDP.trans h.last c s') * (δ + δ) := by
                rw [hsum_W, ENNReal.tsum_mul_right]
          _ = (∑' a : Assignment V Expr, M.cmdDist c a * W a) +
                ε / (2 : ℝ≥0∞) ^ h.steps.length := by
                rw [M.toMDP.tsum_trans_eq_one ((M.toMDP_enabled_iff _ _).mpr hcmd),
                  one_mul, hδ_add]

/-- Minimal reachability probability in `M'` equals that in `M` (`main.tex:468`). -/
theorem minReachProb_assignMDP (M : SymbolicMDP V R BExpr Expr Cmd) (E : Set (Val V R)) :
    M.assignMDP.minReachProb (M.assignTargetStates E) = M.toMDP.minReachProb E := by
  apply le_antisymm
  · rw [MDP.le_minReachProb_iff]
    intro σ
    refine le_trans (M.assignMDP.minReachProb_le _ (liftStrategyAssign M σ)) ?_
    rw [MDP.reachProb_le_iff]
    intro k
    have heq := reachProbWithin_liftStrategyAssign M E σ k (History.init (M.initVal, none))
    exact le_trans (le_of_eq heq) (M.toMDP.le_reachProb _ _ k)
  · rw [MDP.le_minReachProb_iff]
    intro σ'
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
    refine le_trans (M.toMDP.minReachProb_le _ (approxDropStrategy M E σ' (ε : ℝ≥0∞) hε')) ?_
    rw [MDP.reachProb_le_iff]
    intro k
    have hle := reachProbWithin_approxDropStrategy_le M E σ' (ε : ℝ≥0∞) hε' k
      (History.init M.initVal)
    rw [approxLiftHistory_init] at hle
    simpa [MDP.reachProb_eq_reachProbFrom, toMDP_init, assignMDP_init] using hle

end SymbolicMDP

end

end Papers.arxiv_2406_00824
