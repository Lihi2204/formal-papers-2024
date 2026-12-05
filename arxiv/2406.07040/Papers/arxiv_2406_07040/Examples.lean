module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Germán Vega, Roland Groz, Catherine Oriat,
   Michael Foster, Neil Walkinshaw, Adenilso Simão, "Learning EFSM Models with Registers in
   Guards", arXiv:2406.07040, https://arxiv.org/abs/2406.07040. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07040.Algorithms

/-! # Concrete Models, Traces, Joint Non-Vacuity, and Section 5 Audit

Formalizes all concrete EFSM examples and execution traces from
*Learning EFSM Models with Registers in Guards* (`arXiv:2406.07040`):

- **Vending Machine EFSM (`fig:runningexample`, `main.tex:211-240`)**: `vendingEFSM`, proofs of
  determinism, completeness, observability, null outputs `ω`/`Ω`, strong connectivity of
  `fig:vendingNFSM` (`main.tex:326-342`), guard/update closure, register-homing validity of
  `h = coin(100).vend.select(coffee)` (`main.tex:542`), strong characterization validity of
  `W = {select(coffee)}` (`main.tex:538`), joint non-vacuity of all `Theory`/`Algorithms`
  hypotheses (`vendingEFSM_joint_nonvacuity`), the 6-step example trace `fig:example-trace`
  (`main.tex:235-236`), and the complete 39-step `ehW` learning trace across `fig:trace-a`,
  `fig:trace-b`, and `fig:trace-c` (`main.tex:740-914`).
- **ICFEM Vending Machine (`fig:icfem-efsm`, `main.tex:245-263`)**: `icfemVendingEFSM`,
  proof that its guards are register-independent (`GuardsRespect ∅`), and trace-equivalence
  separation from `vendingEFSM` (`vendingEFSM_not_traceEq_icfem`).
- **Section 5 Guard-Traversing EFSM (`fig:ades-bb-2`, `main.tex:928-964`)**: `sec5EFSM`,
  proving determinism, completeness, failure of observability at `s3` on input `b`
  (`sec5EFSM_not_observable`), exact `W = {b(0).a(0)}` output analysis from `s3` (`B.A` for
  `r_a ≤ 0` and `B.B` for `r_a > 0`, refuting the literal `A.B` prose/caption at
  `main.tex:957, 960`) and from `s0` (`B.A`, refuting `B.B` at `main.tex:962`).
-/

public section

namespace Papers.arxiv_2406_07040

/-! ## Example 1: Running-Example Vending Machine (`fig:runningexample`, `main.tex:211-240`) -/

section VendingMachine

/-- Beverage choices in the vending machine (`main.tex:209, 538`). -/
inductive Drink : Type where
  | tea
  | coffee
  deriving DecidableEq

/-- Control states `s₀, s₁` of the vending machine EFSM (`fig:runningexample`). -/
inductive VendState : Type where
  | s0
  | s1
  deriving DecidableEq

/-- Abstract input symbols of the vending machine (`select`, `coin`, `vend`). -/
inductive VendIn : Type where
  | select
  | coin
  | vend
  deriving DecidableEq

/-- Parameter domain `P_I` for each abstract input of the vending machine. -/
abbrev vendInParam : VendIn → Type
  | .select => Drink
  | .coin => ℕ
  | .vend => Unit

/-- Abstract output symbols of the vending machine (`Pay`, `Display`, `Serve`, `ω`, `Ω`). -/
inductive VendOut : Type where
  | pay
  | display
  | serve
  | omega
  | bigOmega
  deriving DecidableEq

instance instFintypeVendOut : Fintype VendOut where
  elems := {.pay, .display, .serve, .omega, .bigOmega}
  complete x := by cases x <;> simp

/-- Parameter domain `P_O` for each abstract output of the vending machine. -/
abbrev vendOutParam : VendOut → Type
  | .pay => ℕ
  | .display => ℕ
  | .serve => Option Drink
  | .omega => Unit
  | .bigOmega => Unit

/-- Register indices `r₁` (selected drink) and `r₂` (balance inserted) (`fig:runningexample`). -/
inductive VendRegIdx : Type where
  | r1
  | r2
  deriving DecidableEq

/-- Register domains for `r₁ : Option Drink` and `r₂ : ℕ`. -/
abbrev vendRegDom : VendRegIdx → Type
  | .r1 => Option Drink
  | .r2 => ℕ

/-- Construct a vending-machine register configuration `(r₁ = d, r₂ = bal)`. -/
def mkVendReg (d : Option Drink) (bal : ℕ) : RegConfig VendRegIdx vendRegDom
  | .r1 => d
  | .r2 => bal

@[simp]
theorem mkVendReg_r1 (d : Option Drink) (bal : ℕ) : mkVendReg d bal .r1 = d := by
  rfl

@[simp]
theorem mkVendReg_r2 (d : Option Drink) (bal : ℕ) : mkVendReg d bal .r2 = bal := by
  rfl

/-- Helper converting any `RegConfig VendRegIdx vendRegDom` into `mkVendReg` form. -/
theorem regConfig_eq_mkVendReg (r : RegConfig VendRegIdx vendRegDom) :
    r = mkVendReg (r .r1) (r .r2) := by
  funext i
  cases i <;> rfl

/-- The running-example vending machine EFSM (`fig:runningexample`, `main.tex:211-240`),
completed with implicit `Ω` refusal self-loops (`main.tex:538, 745, 828`). -/
def vendingEFSM :
    EFSM VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam VendOut vendOutParam where
  transitions :=
    [ { src := .s0, inSym := .select, outSym := .pay
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ 0
        updFun := fun d _ ↦ mkVendReg (some d) 0
        tgt := .s1 },
      { src := .s0, inSym := .coin, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s0 },
      { src := .s0, inSym := .vend, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s0 },
      { src := .s1, inSym := .select, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s1 },
      { src := .s1, inSym := .coin, outSym := .display
        guard := fun _ _ ↦ true
        outFun := fun c r ↦ r .r2 + c
        updFun := fun c r ↦ mkVendReg (r .r1) (r .r2 + c)
        tgt := .s1 },
      { src := .s1, inSym := .vend, outSym := .omega
        guard := fun _ r ↦ decide (r .r2 < 100)
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s1 },
      { src := .s1, inSym := .vend, outSym := .serve
        guard := fun _ r ↦ decide (100 ≤ r .r2)
        outFun := fun _ r ↦ r .r1
        updFun := fun _ r ↦ r
        tgt := .s0 } ]

/-- Direct computable single-step function for `vendingEFSM`. -/
def vendingEvalStep (cfg : VendState × RegConfig VendRegIdx vendRegDom)
    (inp : ConcreteIn VendIn vendInParam) :
    ConcreteOut VendOut vendOutParam × (VendState × RegConfig VendRegIdx vendRegDom) :=
  match cfg.1, inp with
  | .s0, ⟨.select, d⟩ => (⟨.pay, 0⟩, (.s1, mkVendReg (some d) 0))
  | .s0, ⟨.coin, _⟩ => (⟨.bigOmega, ()⟩, (.s0, cfg.2))
  | .s0, ⟨.vend, ()⟩ => (⟨.bigOmega, ()⟩, (.s0, cfg.2))
  | .s1, ⟨.select, _⟩ => (⟨.bigOmega, ()⟩, (.s1, cfg.2))
  | .s1, ⟨.coin, c⟩ => (⟨.display, cfg.2 .r2 + c⟩, (.s1, mkVendReg (cfg.2 .r1) (cfg.2 .r2 + c)))
  | .s1, ⟨.vend, ()⟩ =>
    if cfg.2 .r2 < 100 then (⟨.omega, ()⟩, (.s1, cfg.2))
    else (⟨.serve, cfg.2 .r1⟩, (.s0, cfg.2))

/-- Every evaluation of `vendingEvalStep` is a valid concrete step of `vendingEFSM`. -/
theorem vendingEFSM_step_eval (cfg : VendState × RegConfig VendRegIdx vendRegDom)
    (inp : ConcreteIn VendIn vendInParam) :
    vendingEFSM.Step cfg (inp, (vendingEvalStep cfg inp).1) (vendingEvalStep cfg inp).2 := by
  rcases cfg with ⟨s, r⟩
  rcases inp with ⟨x, v⟩
  cases s <;> cases x
  · have ht : (⟨.s0, .select, .pay, fun _ _ ↦ true, fun _ _ ↦ 0,
        fun d _ ↦ mkVendReg (some d) 0, .s1⟩ :
        Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
          VendOut vendOutParam) ∈ vendingEFSM.transitions := by simp [vendingEFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s0, .coin, .bigOmega, fun _ _ ↦ true, fun _ _ ↦ (),
        fun _ r ↦ r, .s0⟩ :
        Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
          VendOut vendOutParam) ∈ vendingEFSM.transitions := by simp [vendingEFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s0, .vend, .bigOmega, fun _ _ ↦ true, fun _ _ ↦ (),
        fun _ r ↦ r, .s0⟩ :
        Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
          VendOut vendOutParam) ∈ vendingEFSM.transitions := by simp [vendingEFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s1, .select, .bigOmega, fun _ _ ↦ true, fun _ _ ↦ (),
        fun _ r ↦ r, .s1⟩ :
        Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
          VendOut vendOutParam) ∈ vendingEFSM.transitions := by simp [vendingEFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s1, .coin, .display, fun _ _ ↦ true, fun c r ↦ r .r2 + c,
        fun c r ↦ mkVendReg (r .r1) (r .r2 + c), .s1⟩ :
        Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
          VendOut vendOutParam) ∈ vendingEFSM.transitions := by simp [vendingEFSM]
    exact EFSM.step_of_mem ht r v rfl
  · by_cases hlt : r .r2 < 100
    · simp only [vendingEvalStep, hlt, ↓reduceIte]
      have ht : (⟨.s1, .vend, .omega, fun _ r ↦ decide (r .r2 < 100),
          fun _ _ ↦ (), fun _ r ↦ r, .s1⟩ :
          Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
            VendOut vendOutParam) ∈ vendingEFSM.transitions := by
        simp [vendingEFSM]
      exact EFSM.step_of_mem ht r v (by simp [hlt])
    · have hge : 100 ≤ r .r2 := Nat.le_of_not_lt hlt
      simp only [vendingEvalStep, hlt, ↓reduceIte]
      have ht : (⟨.s1, .vend, .serve, fun _ r ↦ decide (100 ≤ r .r2),
          fun _ r ↦ r .r1, fun _ r ↦ r, .s0⟩ :
          Transition VendState (RegConfig VendRegIdx vendRegDom) VendIn vendInParam
            VendOut vendOutParam) ∈ vendingEFSM.transitions := by
        simp [vendingEFSM]
      exact EFSM.step_of_mem ht r v (by simp [hge])

/-- `vendingEFSM` is concretely complete. -/
theorem vendingEFSM_complete : vendingEFSM.Complete := by
  rw [EFSM.complete_iff]
  intro cfg inp
  exact ⟨(vendingEvalStep cfg inp).1, (vendingEvalStep cfg inp).2, vendingEFSM_step_eval cfg inp⟩

/-- Every concrete step of `vendingEFSM` matches `vendingEvalStep`. -/
theorem vendingEFSM_step_eq_eval {cfg cfg' : VendState × RegConfig VendRegIdx vendRegDom}
    {inp : ConcreteIn VendIn vendInParam} {out : ConcreteOut VendOut vendOutParam}
    (h : vendingEFSM.Step cfg (inp, out) cfg') :
    out = (vendingEvalStep cfg inp).1 ∧ cfg' = (vendingEvalStep cfg inp).2 := by
  rcases EFSM.step_iff.mp h with ⟨t, ht, hf⟩
  simp only [vendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf with
    | mk r v hg =>
      have hlt : r .r2 < 100 := of_decide_eq_true hg
      simp [vendingEvalStep, hlt]
  · cases hf with
    | mk r v hg =>
      have hge : 100 ≤ r .r2 := of_decide_eq_true hg
      have hnlt : ¬ r .r2 < 100 := Nat.not_lt.mpr hge
      simp [vendingEvalStep, hnlt]

/-- `vendingEFSM` is concretely deterministic (`main.tex:346`). -/
theorem vendingEFSM_deterministic : vendingEFSM.Deterministic := by
  rw [EFSM.deterministic_iff]
  intro cfg inp out₁ cfg₁' out₂ cfg₂' h₁ h₂
  rcases vendingEFSM_step_eq_eval h₁ with ⟨ho₁, hc₁⟩
  rcases vendingEFSM_step_eq_eval h₂ with ⟨ho₂, hc₂⟩
  exact ⟨ho₁.trans ho₂.symm, hc₁.trans hc₂.symm⟩

/-- `vendingEFSM` is observable (`main.tex:346`). -/
theorem vendingEFSM_observable : vendingEFSM.Observable := by
  apply EFSM.observable_of_transitions
  intro t₁ ht₁ t₂ ht₂ hsrc hin hout
  simp only [vendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

/-- Both `ω` and `Ω` are null/state-preserving outputs for `vendingEFSM`
(`main.tex:265, 1066-1072`). -/
theorem vendingEFSM_omega_isNull :
    vendingEFSM.IsNullOutput .omega ∧ vendingEFSM.IsNullOutput .bigOmega := by
  constructor <;> rw [EFSM.isNullOutput_iff] <;>
    intro s r inp w s' r' hstep <;>
    rcases EFSM.step_iff.mp hstep with ⟨t, ht, hf⟩ <;>
    simp only [vendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    (rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hf <;> exact ⟨rfl, rfl⟩)

/-- The control NFSM of `vendingEFSM` (`fig:vendingNFSM`, `main.tex:326-342`) is strongly
connected (`main.tex:346`). -/
theorem vendingEFSM_controlNFSM_stronglyConnected :
    vendingEFSM.controlNFSM.StronglyConnected := by
  rw [ControlNFSM.stronglyConnected_iff_deltaStar]
  have h01 : vendingEFSM.controlNFSM.delta .s0 .select .pay = some .s1 := by
    have hst := vendingEFSM_step_eval (.s0, mkVendReg none 0) ⟨.select, .coffee⟩
    simpa [vendingEvalStep] using vendingEFSM_observable.controlNFSM_step hst
  have h10 : vendingEFSM.controlNFSM.delta .s1 .vend .serve = some .s0 := by
    have hst := vendingEFSM_step_eval (.s1, mkVendReg (some .coffee) 100) ⟨.vend, ()⟩
    simpa [vendingEvalStep] using vendingEFSM_observable.controlNFSM_step hst
  intro s₁ s₂
  cases s₁ <;> cases s₂
  · exact ⟨[], by simp⟩
  · exact ⟨[(.select, .pay)], by simp [h01]⟩
  · exact ⟨[(.vend, .serve)], by simp [h10]⟩
  · exact ⟨[], by simp⟩

/-- All guards of `vendingEFSM` depend only on register `r₂` (and hence on `Set.univ`). -/
theorem vendingEFSM_guardsRespect_r2 :
    vendingEFSM.GuardsRespect ({VendRegIdx.r2} : Set VendRegIdx) := by
  rw [EFSM.guardsRespect_iff]
  intro t ht v r₁ r₂ hreq
  have h2 : r₁ .r2 = r₂ .r2 := (RegConfig.restrict_eq_iff.mp hreq) .r2 (by simp)
  simp only [vendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [h2]
  · simp [h2]

/-- Register updates of `vendingEFSM` are closed on `Set.univ`. -/
theorem vendingEFSM_updatesClosed_univ :
    vendingEFSM.UpdatesClosed (Set.univ : Set VendRegIdx) := by
  rw [EFSM.updatesClosed_iff]
  intro t _ v r₁ r₂ hreq _ _
  have hr : r₁ = r₂ := by
    funext i
    exact (RegConfig.restrict_eq_iff.mp hreq) i trivial
  subst hr
  rfl

/-- Multi-step computable evaluator for `vendingEFSM`. -/
def vendingEvalWord (cfg : VendState × RegConfig VendRegIdx vendRegDom) :
    List (ConcreteIn VendIn vendInParam) →
      List (ConcreteOut VendOut vendOutParam) × (VendState × RegConfig VendRegIdx vendRegDom)
  | [] => ([], cfg)
  | x :: xs =>
    let step1 := vendingEvalStep cfg x
    let rest := vendingEvalWord step1.2 xs
    (step1.1 :: rest.1, rest.2)

/-- `vendingEvalWord` produces a genuine `EFSM.Exec` of `vendingEFSM`. -/
theorem vendingEFSM_exec_evalWord (cfg : VendState × RegConfig VendRegIdx vendRegDom)
    (xs : List (ConcreteIn VendIn vendInParam)) :
    vendingEFSM.Exec cfg xs (vendingEvalWord cfg xs).1 (vendingEvalWord cfg xs).2 := by
  induction xs generalizing cfg with
  | nil => exact EFSM.Exec.nil vendingEFSM cfg
  | cons x xs ih =>
    rw [vendingEvalWord, EFSM.exec_cons_iff]
    exact ⟨(vendingEvalStep cfg x).2, vendingEFSM_step_eval cfg x, ih (vendingEvalStep cfg x).2⟩

/-- Any concrete execution of `vendingEFSM` coincides with `vendingEvalWord`. -/
theorem vendingEFSM_exec_eq_evalWord {cfg cfg' : VendState × RegConfig VendRegIdx vendRegDom}
    {xs : List (ConcreteIn VendIn vendInParam)} {ys : List (ConcreteOut VendOut vendOutParam)}
    (h : vendingEFSM.Exec cfg xs ys cfg') :
    ys = (vendingEvalWord cfg xs).1 ∧ cfg' = (vendingEvalWord cfg xs).2 :=
  vendingEFSM_deterministic.exec_unique h (vendingEFSM_exec_evalWord cfg xs)

/-- The register-homing sequence `h = coin(100).vend.select(coffee)` (`main.tex:542`). -/
def vendingH : List (ConcreteIn VendIn vendInParam) :=
  [⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩]

/-- `vendingH` unconditionally resets `vendingEFSM` to `(s₁, (some coffee, 0))` from every
configuration, and is therefore a valid register-homing sequence for `Rg = Set.univ`
(`main.tex:542`). -/
theorem vendingEFSM_homing_valid :
    IsRegisterHomingSeq vendingEFSM (Set.univ : Set VendRegIdx) vendingH := by
  refine isRegisterHomingSeq_of_resetting (by simp [vendingH]) .s1
    ((mkVendReg (some .coffee) 0).restrict Set.univ) ?_
  intro s r ys s' r' hexec
  rcases vendingEFSM_exec_eq_evalWord hexec with ⟨_, hcfg⟩
  cases s
  · simp only [vendingH, vendingEvalWord, vendingEvalStep, Prod.mk.injEq] at hcfg
    exact ⟨hcfg.1, congrArg (RegConfig.restrict Set.univ) hcfg.2⟩
  · have hnlt : ¬ r .r2 + 100 < 100 := Nat.not_lt.mpr (Nat.le_add_left 100 (r .r2))
    simp only [vendingH, vendingEvalWord, vendingEvalStep, mkVendReg_r2, hnlt, ↓reduceIte,
      Prod.mk.injEq] at hcfg
    exact ⟨hcfg.1, congrArg (RegConfig.restrict Set.univ) hcfg.2⟩

/-- The characterization set `W = {select(coffee)}` (`main.tex:538`). -/
def vendingW : Set (List (ConcreteIn VendIn vendInParam)) :=
  {[⟨.select, .coffee⟩]}

/-- `vendingW = {select(coffee)}` is a strong characterization set for `vendingEFSM` relative to
`Rw = {r₁}` (`main.tex:538`): from `s₀` it emits `[Pay]`, whereas from `s₁` it emits `[Ω]`. -/
theorem vendingEFSM_charSet_valid :
    IsCharSet vendingEFSM ({VendRegIdx.r1} : Set VendRegIdx) vendingW := by
  rw [isCharSet_iff]
  refine ⟨?_, ?_⟩
  · intro w hw
    have hwEq : w = [⟨.select, .coffee⟩] := by simpa [vendingW] using hw
    subst hwEq
    rw [EFSM.wordInvariantOn_iff]
    intro s r₁ r₂ ys₁ ys₂ cfg₁' cfg₂' _ h₁ h₂
    rcases vendingEFSM_exec_eq_evalWord h₁ with ⟨hy₁, _⟩
    rcases vendingEFSM_exec_eq_evalWord h₂ with ⟨hy₂, _⟩
    subst hy₁ hy₂
    cases s <;> rfl
  · intro s₁ s₂ r hne
    refine ⟨[⟨.select, .coffee⟩], by simp [vendingW], ?_⟩
    intro ys₁ cfg₁' ys₂ cfg₂' h₁ h₂
    rcases vendingEFSM_exec_eq_evalWord h₁ with ⟨hy₁, _⟩
    rcases vendingEFSM_exec_eq_evalWord h₂ with ⟨hy₂, _⟩
    subst hy₁ hy₂
    cases s₁ <;> cases s₂
    · exact absurd rfl hne
    · simp [vendingEvalWord, vendingEvalStep]
    · simp [vendingEvalWord, vendingEvalStep]
    · exact absurd rfl hne

/-- **Joint Non-Vacuity Witness on the Running-Example Vending Machine**:
Simultaneously instantiates all standing assumptions of `Theory.lean` and `Algorithms.lean` on
`vendingEFSM` (a concrete, non-degenerate 2-state register-guarded EFSM) and verifies termination
and exact state recovery of Algorithm 1 (`Home`) starting from `(s₀, (none, 0))`. -/
theorem vendingEFSM_joint_nonvacuity :
    vendingEFSM.Deterministic ∧
    vendingEFSM.Complete ∧
    vendingEFSM.Observable ∧
    vendingEFSM.controlNFSM.StronglyConnected ∧
    vendingEFSM.GuardsRespect (Set.univ : Set VendRegIdx) ∧
    vendingEFSM.UpdatesClosed (Set.univ : Set VendRegIdx) ∧
    IsRegisterHomingSeq vendingEFSM (Set.univ : Set VendRegIdx) vendingH ∧
    IsCharSet vendingEFSM ({VendRegIdx.r1} : Set VendRegIdx) vendingW ∧
    ∃ cfgH q H',
      homeExec vendingEFSM vendingEFSM_complete ({VendRegIdx.r1} : Set VendRegIdx)
        vendingW vendingH (Fintype.card VendOut ^ vendingH.length * 1 + 1)
        (.s0, mkVendReg none 0) HomingTable.empty = some (cfgH, q, H') ∧
      H'.Sound vendingEFSM vendingEFSM_complete vendingH ∧
      q = vendingEFSM.charStateOf vendingEFSM_complete ({VendRegIdx.r1} : Set VendRegIdx)
        vendingW cfgH.1 cfgH.2 := by
  have hgrdUniv : vendingEFSM.GuardsRespect (Set.univ : Set VendRegIdx) :=
    vendingEFSM_guardsRespect_r2.mono (Set.subset_univ _)
  let hWfin : Fintype vendingW := Set.fintypeSingleton _
  have hcardW : @Fintype.card vendingW hWfin = 1 := by
    let _ : Fintype vendingW := hWfin
    have : Subsingleton vendingW := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha : a.1 = [⟨.select, .coffee⟩] := by simpa [vendingW] using a.2
      have hb : b.1 = [⟨.select, .coffee⟩] := by simpa [vendingW] using b.2
      exact ha.trans hb.symm
    exact Fintype.card_ofSubsingleton ⟨[⟨.select, .coffee⟩], by simp [vendingW]⟩
  have hhome := @home_from_empty_terminates_in_bound _ _ _ _ _ _ _ _
    vendingEFSM vendingEFSM_complete ({VendRegIdx.r1} : Set VendRegIdx) (Set.univ : Set VendRegIdx)
    (Set.subset_univ _) vendingW hWfin vendingH
    vendingEFSM_homing_valid (isCharSet_iff.mp vendingEFSM_charSet_valid).1
    (.s0, mkVendReg none 0)
  rw [hcardW] at hhome
  exact ⟨vendingEFSM_deterministic, vendingEFSM_complete, vendingEFSM_observable,
    vendingEFSM_controlNFSM_stronglyConnected, hgrdUniv, vendingEFSM_updatesClosed_univ,
    vendingEFSM_homing_valid, vendingEFSM_charSet_valid, hhome⟩

/-- **Verification of `fig:example-trace` (`main.tex:235-236`)**:
Executing `⟨select(tea), coin(50), vend(), coin(50), coin(50), vend()⟩` from `(s₀, (none, 0))`
produces `⟨Pay(0), Display(50), ω, Display(100), Display(150), Serve(tea)⟩` and ends in
`(s₀, (some tea, 150))`. -/
theorem vendingEFSM_example_trace :
    vendingEFSM.Exec (.s0, mkVendReg none 0)
      [⟨.select, .tea⟩, ⟨.coin, 50⟩, ⟨.vend, ()⟩, ⟨.coin, 50⟩, ⟨.coin, 50⟩, ⟨.vend, ()⟩]
      [⟨.pay, 0⟩, ⟨.display, 50⟩, ⟨.omega, ()⟩, ⟨.display, 100⟩, ⟨.display, 150⟩,
        ⟨.serve, some .tea⟩]
      (.s0, mkVendReg (some .tea) 150) := by
  have h := vendingEFSM_exec_evalWord (.s0, mkVendReg none 0)
    [⟨.select, .tea⟩, ⟨.coin, 50⟩, ⟨.vend, ()⟩, ⟨.coin, 50⟩, ⟨.coin, 50⟩, ⟨.vend, ()⟩]
  simpa [vendingEvalWord, vendingEvalStep, mkVendReg] using h

/-- Inputs of the complete 39-step `ehW` trace on the vending machine (`fig:trace-a` steps 1–11,
`fig:trace-b` steps 12–28, `fig:trace-c` steps 29–39, `main.tex:740-914`). -/
def vendingFullTraceInputs : List (ConcreteIn VendIn vendInParam) :=
  -- fig:trace-a (steps 1–11): homing tails
  [ ⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩, ⟨.select, .coffee⟩,
    ⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩, ⟨.select, .coffee⟩,
    ⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩,
  -- fig:trace-b (steps 12–28): NFSM learning (guarded vend -> ω at step 20)
    ⟨.coin, 100⟩, ⟨.select, .coffee⟩, ⟨.select, .coffee⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩,
    ⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩,
    ⟨.vend, ()⟩, ⟨.coin, 100⟩, ⟨.vend, ()⟩,
    ⟨.coin, 100⟩, ⟨.select, .coffee⟩, ⟨.select, .coffee⟩,
    ⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.vend, ()⟩,
  -- fig:trace-c (steps 29–39): EFSM sampling + Serve(tea) counterexample
    ⟨.select, .coffee⟩, ⟨.coin, 50⟩, ⟨.coin, 200⟩,
    ⟨.coin, 100⟩, ⟨.vend, ()⟩, ⟨.select, .coffee⟩, ⟨.coin, 100⟩, ⟨.vend, ()⟩,
    ⟨.select, .tea⟩, ⟨.coin, 100⟩, ⟨.vend, ()⟩ ]

/-- Expected concrete outputs of all 39 steps of `fig:trace-a`, `fig:trace-b`, and `fig:trace-c`
(`main.tex:740-914`). -/
def vendingFullTraceOutputs : List (ConcreteOut VendOut vendOutParam) :=
  -- fig:trace-a (steps 1–11)
  [ ⟨.bigOmega, ()⟩, ⟨.bigOmega, ()⟩, ⟨.pay, 0⟩, ⟨.bigOmega, ()⟩,
    ⟨.display, 100⟩, ⟨.serve, some .coffee⟩, ⟨.pay, 0⟩, ⟨.bigOmega, ()⟩,
    ⟨.display, 100⟩, ⟨.serve, some .coffee⟩, ⟨.pay, 0⟩,
  -- fig:trace-b (steps 12–28)
    ⟨.display, 100⟩, ⟨.bigOmega, ()⟩, ⟨.bigOmega, ()⟩, ⟨.serve, some .coffee⟩, ⟨.pay, 0⟩,
    ⟨.display, 100⟩, ⟨.serve, some .coffee⟩, ⟨.pay, 0⟩,
    ⟨.omega, ()⟩, ⟨.display, 100⟩, ⟨.serve, some .coffee⟩,
    ⟨.bigOmega, ()⟩, ⟨.pay, 0⟩, ⟨.bigOmega, ()⟩,
    ⟨.display, 100⟩, ⟨.serve, some .coffee⟩, ⟨.bigOmega, ()⟩,
  -- fig:trace-c (steps 29–39)
    ⟨.pay, 0⟩, ⟨.display, 50⟩, ⟨.display, 250⟩,
    ⟨.display, 350⟩, ⟨.serve, some .coffee⟩, ⟨.pay, 0⟩, ⟨.display, 100⟩, ⟨.serve, some .coffee⟩,
    ⟨.pay, 0⟩, ⟨.display, 100⟩, ⟨.serve, some .tea⟩ ]

/-- **Exact 39-Step Verification of `fig:trace-a`, `fig:trace-b`, and `fig:trace-c`
(`main.tex:740-914`)**:
Starting from `(s₀, (none, 0))`, executing all 39 concrete inputs produces the exact 39 concrete
outputs shown in Figures 5–7 and terminates in `(s₀, (some tea, 100))`. -/
theorem vendingEFSM_full_39step_trace :
    vendingFullTraceInputs.length = 39 ∧
    vendingEFSM.Exec (.s0, mkVendReg none 0)
      vendingFullTraceInputs vendingFullTraceOutputs (.s0, mkVendReg (some .tea) 100) := by
  refine ⟨rfl, ?_⟩
  have h := vendingEFSM_exec_evalWord (.s0, mkVendReg none 0) vendingFullTraceInputs
  simpa [vendingFullTraceInputs, vendingFullTraceOutputs, vendingEvalWord, vendingEvalStep,
    mkVendReg] using h

/-- **Audit of Step 16 Reference State in `fig:trace-b` (`main.tex:808`)**:
After step 16 (`select(coffee)/Pay(0)`), the SUL is actually in state `s₁` (not `s₀` as written in
the reference annotation `\state[s0]{?}` at `main.tex:808`), which is why step 17 (`coin(100)`)
produces `Display(100)` rather than `Ω`. -/
theorem vendingEFSM_step16_state_is_s1 :
    (vendingEvalWord (.s0, mkVendReg none 0) (vendingFullTraceInputs.take 16)).2.1 = .s1 := by
  rfl

end VendingMachine

/-! ## Example 2: ICFEM Vending Machine (`fig:icfem-efsm`, `main.tex:245-263`) -/

section IcfemVending

/-- Control states `s₀, s₁, s₂` of the ICFEM vending machine without registers in guards
(`fig:icfem-efsm`, `main.tex:245-263`). -/
inductive IcfemState : Type where
  | s0
  | s1
  | s2
  deriving DecidableEq

/-- The ICFEM vending machine EFSM (`fig:icfem-efsm`, `main.tex:245-263`) adapted to the shared
vending-machine alphabet (`select`, `coin`, `vend`), where coins below 100 are rejected (`ω`)
because registers cannot appear in guards (`main.tex:242-244`). -/
def icfemVendingEFSM :
    EFSM IcfemState (RegConfig VendRegIdx vendRegDom)
      VendIn vendInParam VendOut vendOutParam where
  transitions :=
    [ { src := .s0, inSym := .select, outSym := .pay
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ 0
        updFun := fun d _ ↦ mkVendReg (some d) 0
        tgt := .s1 },
      { src := .s0, inSym := .coin, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s0 },
      { src := .s0, inSym := .vend, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s0 },
      { src := .s1, inSym := .select, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s1 },
      { src := .s1, inSym := .coin, outSym := .omega
        guard := fun c _ ↦ decide (c < 100)
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s1 },
      { src := .s1, inSym := .coin, outSym := .display
        guard := fun c _ ↦ decide (100 ≤ c)
        outFun := fun c r ↦ r .r2 + c
        updFun := fun c r ↦ mkVendReg (r .r1) (r .r2 + c)
        tgt := .s2 },
      { src := .s1, inSym := .vend, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s1 },
      { src := .s2, inSym := .select, outSym := .bigOmega
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := .s2 },
      { src := .s2, inSym := .coin, outSym := .display
        guard := fun _ _ ↦ true
        outFun := fun c r ↦ r .r2 + c
        updFun := fun c r ↦ mkVendReg (r .r1) (r .r2 + c)
        tgt := .s2 },
      { src := .s2, inSym := .vend, outSym := .serve
        guard := fun _ _ ↦ true
        outFun := fun _ r ↦ r .r1
        updFun := fun _ r ↦ r
        tgt := .s0 } ]

/-- Every guard of `icfemVendingEFSM` is completely independent of registers (`GuardsRespect ∅`,
`main.tex:242-244`). -/
theorem icfemVendingEFSM_guards_register_independent :
    icfemVendingEFSM.GuardsRespect (∅ : Set VendRegIdx) := by
  rw [EFSM.guardsRespect_iff]
  intro t ht v r₁ r₂ _
  simp only [icfemVendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Behavioral separation between `vendingEFSM` (registers in guards) and `icfemVendingEFSM`
(no registers in guards, `main.tex:242-244`): paying two 50-cent coins and vending serves tea in
`vendingEFSM` but is refused in `icfemVendingEFSM`, so they are not trace-equivalent. -/
theorem vendingEFSM_not_traceEq_icfem :
    ¬ Cslib.LTS.TraceEq vendingEFSM.toLTS icfemVendingEFSM.toLTS
      (.s0, mkVendReg none 0) (.s0, mkVendReg none 0) := by
  intro htr
  let xs : List (ConcreteIn VendIn vendInParam) :=
    [⟨.select, .tea⟩, ⟨.coin, 50⟩, ⟨.coin, 50⟩, ⟨.vend, ()⟩]
  let ys : List (ConcreteOut VendOut vendOutParam) :=
    [⟨.pay, 0⟩, ⟨.display, 50⟩, ⟨.display, 100⟩, ⟨.serve, some .tea⟩]
  have hv : vendingEFSM.Exec (.s0, mkVendReg none 0) xs ys (.s0, mkVendReg (some .tea) 100) := by
    have h := vendingEFSM_exec_evalWord (.s0, mkVendReg none 0) xs
    simpa [xs, ys, vendingEvalWord, vendingEvalStep, mkVendReg] using h
  have hmem : xs.zip ys ∈ vendingEFSM.toLTS.traces (.s0, mkVendReg none 0) :=
    ⟨(.s0, mkVendReg (some .tea) 100), (EFSM.exec_iff.mp hv).2⟩
  rw [htr] at hmem
  rcases hmem with ⟨cfg', hm⟩
  simp only [xs, ys, List.zip_cons_cons, List.zip_nil_right, Cslib.LTS.MTr.cons_iff,
    EFSM.toLTS_tr_iff] at hm
  rcases hm with ⟨c₁, hs₁, c₂, hs₂, _⟩
  rcases EFSM.step_iff.mp hs₁ with ⟨t₁, ht₁, hf₁⟩
  simp only [icfemVendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht₁
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hf₁
  rcases EFSM.step_iff.mp hs₂ with ⟨t₂, ht₂, hf₂⟩
  simp only [icfemVendingEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht₂
  rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hf₂
  · cases hf₂
  · cases hf₂
  · cases hf₂
  · cases hf₂
  · cases hf₂ with
    | mk _ _ hg => exact absurd hg (by decide)
  · cases hf₂
  · cases hf₂
  · cases hf₂
  · cases hf₂

end IcfemVending

/-! ## Example 3: Section 5 Guard-Traversing EFSM (`fig:ades-bb-2`, `main.tex:928-964`) -/

section GuardTraversingExample

/-- Control states `s₀, s₁, s₂, s₃` of `fig:ades-bb-2` (`main.tex:930-959`). -/
inductive Sec5State : Type where
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq

/-- Abstract inputs `a, b` of `fig:ades-bb-2`. -/
inductive Sec5In : Type where
  | a
  | b
  deriving DecidableEq

/-- Abstract outputs `A, B` of `fig:ades-bb-2`. -/
inductive Sec5Out : Type where
  | A
  | B
  deriving DecidableEq

/-- Parameter domain `P_O` for `fig:ades-bb-2` (`A(ℤ)` and unparameterized `B`). -/
abbrev sec5OutParam : Sec5Out → Type
  | .A => ℤ
  | .B => Unit

/-- Register indices `r_a, r_b, r_A` of `fig:ades-bb-2` (`main.tex:961`). -/
inductive Sec5RegIdx : Type where
  | ra
  | rb
  | rA
  deriving DecidableEq

/-- Construct a register configuration `(r_a, r_b, r_A)` for `fig:ades-bb-2`. -/
def mkSec5Reg (a b outA : ℤ) : RegConfig Sec5RegIdx (fun _ ↦ ℤ)
  | .ra => a
  | .rb => b
  | .rA => outA

@[simp]
theorem mkSec5Reg_ra (a b outA : ℤ) : mkSec5Reg a b outA .ra = a := by
  rfl

@[simp]
theorem mkSec5Reg_rb (a b outA : ℤ) : mkSec5Reg a b outA .rb = b := by
  rfl

@[simp]
theorem mkSec5Reg_rA (a b outA : ℤ) : mkSec5Reg a b outA .rA = outA := by
  rfl

/-- Exact EFSM from `fig:ades-bb-2` (`main.tex:942-954`), with observable last-value parameter
updates (`a(i_a)` sets `r_a := i_a`, `b(i_b)` sets `r_b := i_b`, `A(v)` sets `r_A := v`). -/
def sec5EFSM :
    EFSM Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ))
      Sec5In (fun _ ↦ ℤ) Sec5Out sec5OutParam where
  transitions :=
    [ -- s0 transitions (main.tex:942-943)
      { src := .s0, inSym := .a, outSym := .A
        guard := fun _ _ ↦ true
        outFun := fun ia r ↦ ia + r .rb
        updFun := fun ia r ↦ mkSec5Reg ia (r .rb) (ia + r .rb)
        tgt := .s1 },
      { src := .s0, inSym := .b, outSym := .B
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA)
        tgt := .s3 },
      -- s1 transitions (main.tex:945-947)
      { src := .s1, inSym := .a, outSym := .B
        guard := fun _ r ↦ decide (r .rb ≤ r .ra)
        outFun := fun _ _ ↦ ()
        updFun := fun ia r ↦ mkSec5Reg ia (r .rb) (r .rA)
        tgt := .s2 },
      { src := .s1, inSym := .a, outSym := .A
        guard := fun _ r ↦ decide (r .ra < r .rb)
        outFun := fun ia r ↦ ia * r .rb
        updFun := fun ia r ↦ mkSec5Reg ia (r .rb) (ia * r .rb)
        tgt := .s3 },
      { src := .s1, inSym := .b, outSym := .B
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA)
        tgt := .s0 },
      -- s2 transitions (main.tex:949-950)
      { src := .s2, inSym := .a, outSym := .B
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun ia r ↦ mkSec5Reg ia (r .rb) (r .rA)
        tgt := .s1 },
      { src := .s2, inSym := .b, outSym := .B
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA)
        tgt := .s0 },
      -- s3 transitions (main.tex:952-954)
      { src := .s3, inSym := .a, outSym := .A
        guard := fun _ _ ↦ true
        outFun := fun ia r ↦ ia * r .rb
        updFun := fun ia r ↦ mkSec5Reg ia (r .rb) (ia * r .rb)
        tgt := .s0 },
      { src := .s3, inSym := .b, outSym := .B
        guard := fun ib r ↦ decide (ib < r .ra)
        outFun := fun _ _ ↦ ()
        updFun := fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA)
        tgt := .s2 },
      { src := .s3, inSym := .b, outSym := .B
        guard := fun ib r ↦ decide (r .ra ≤ ib)
        outFun := fun _ _ ↦ ()
        updFun := fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA)
        tgt := .s3 } ]

/-- Direct computable single-step function for `sec5EFSM`. -/
def sec5EvalStep (cfg : Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ))
    (inp : ConcreteIn Sec5In (fun _ ↦ ℤ)) :
    ConcreteOut Sec5Out sec5OutParam × (Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ)) :=
  match cfg.1, inp with
  | .s0, ⟨.a, ia⟩ => (⟨.A, ia + cfg.2 .rb⟩, (.s1, mkSec5Reg ia (cfg.2 .rb) (ia + cfg.2 .rb)))
  | .s0, ⟨.b, ib⟩ => (⟨.B, ()⟩, (.s3, mkSec5Reg (cfg.2 .ra) ib (cfg.2 .rA)))
  | .s1, ⟨.a, ia⟩ =>
    if cfg.2 .rb ≤ cfg.2 .ra then
      (⟨.B, ()⟩, (.s2, mkSec5Reg ia (cfg.2 .rb) (cfg.2 .rA)))
    else
      (⟨.A, ia * cfg.2 .rb⟩, (.s3, mkSec5Reg ia (cfg.2 .rb) (ia * cfg.2 .rb)))
  | .s1, ⟨.b, ib⟩ => (⟨.B, ()⟩, (.s0, mkSec5Reg (cfg.2 .ra) ib (cfg.2 .rA)))
  | .s2, ⟨.a, ia⟩ => (⟨.B, ()⟩, (.s1, mkSec5Reg ia (cfg.2 .rb) (cfg.2 .rA)))
  | .s2, ⟨.b, ib⟩ => (⟨.B, ()⟩, (.s0, mkSec5Reg (cfg.2 .ra) ib (cfg.2 .rA)))
  | .s3, ⟨.a, ia⟩ => (⟨.A, ia * cfg.2 .rb⟩, (.s0, mkSec5Reg ia (cfg.2 .rb) (ia * cfg.2 .rb)))
  | .s3, ⟨.b, ib⟩ =>
    if ib < cfg.2 .ra then
      (⟨.B, ()⟩, (.s2, mkSec5Reg (cfg.2 .ra) ib (cfg.2 .rA)))
    else
      (⟨.B, ()⟩, (.s3, mkSec5Reg (cfg.2 .ra) ib (cfg.2 .rA)))

/-- Every evaluation of `sec5EvalStep` is a genuine concrete step of `sec5EFSM`. -/
theorem sec5EFSM_step_eval (cfg : Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ))
    (inp : ConcreteIn Sec5In (fun _ ↦ ℤ)) :
    sec5EFSM.Step cfg (inp, (sec5EvalStep cfg inp).1) (sec5EvalStep cfg inp).2 := by
  rcases cfg with ⟨s, r⟩
  rcases inp with ⟨x, v⟩
  cases s <;> cases x
  · have ht : (⟨.s0, .a, .A, fun _ _ ↦ true, fun ia r ↦ ia + r .rb,
        fun ia r ↦ mkSec5Reg ia (r .rb) (ia + r .rb), .s1⟩ :
        Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
          Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by simp [sec5EFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s0, .b, .B, fun _ _ ↦ true, fun _ _ ↦ (),
        fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA), .s3⟩ :
        Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
          Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by simp [sec5EFSM]
    exact EFSM.step_of_mem ht r v rfl
  · by_cases hle : r .rb ≤ r .ra
    · simp only [sec5EvalStep, hle, ↓reduceIte]
      have ht : (⟨.s1, .a, .B, fun _ r ↦ decide (r .rb ≤ r .ra), fun _ _ ↦ (),
          fun ia r ↦ mkSec5Reg ia (r .rb) (r .rA), .s2⟩ :
          Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
            Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by
        simp [sec5EFSM]
      exact EFSM.step_of_mem ht r v (by simp [hle])
    · have hlt : r .ra < r .rb := Int.lt_of_not_ge hle
      simp only [sec5EvalStep, hle, ↓reduceIte]
      have ht : (⟨.s1, .a, .A, fun _ r ↦ decide (r .ra < r .rb), fun ia r ↦ ia * r .rb,
          fun ia r ↦ mkSec5Reg ia (r .rb) (ia * r .rb), .s3⟩ :
          Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
            Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by
        simp [sec5EFSM]
      exact EFSM.step_of_mem ht r v (by simp [hlt])
  · have ht : (⟨.s1, .b, .B, fun _ _ ↦ true, fun _ _ ↦ (),
        fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA), .s0⟩ :
        Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
          Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by simp [sec5EFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s2, .a, .B, fun _ _ ↦ true, fun _ _ ↦ (),
        fun ia r ↦ mkSec5Reg ia (r .rb) (r .rA), .s1⟩ :
        Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
          Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by simp [sec5EFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s2, .b, .B, fun _ _ ↦ true, fun _ _ ↦ (),
        fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA), .s0⟩ :
        Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
          Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by simp [sec5EFSM]
    exact EFSM.step_of_mem ht r v rfl
  · have ht : (⟨.s3, .a, .A, fun _ _ ↦ true, fun ia r ↦ ia * r .rb,
        fun ia r ↦ mkSec5Reg ia (r .rb) (ia * r .rb), .s0⟩ :
        Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
          Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by simp [sec5EFSM]
    exact EFSM.step_of_mem ht r v rfl
  · by_cases hlt : v < r .ra
    · simp only [sec5EvalStep, hlt, ↓reduceIte]
      have ht : (⟨.s3, .b, .B, fun ib r ↦ decide (ib < r .ra), fun _ _ ↦ (),
          fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA), .s2⟩ :
          Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
            Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by
        simp [sec5EFSM]
      exact EFSM.step_of_mem ht r v (by simp [hlt])
    · have hle : r .ra ≤ v := le_of_not_gt hlt
      simp only [sec5EvalStep, hlt, ↓reduceIte]
      have ht : (⟨.s3, .b, .B, fun ib r ↦ decide (r .ra ≤ ib), fun _ _ ↦ (),
          fun ib r ↦ mkSec5Reg (r .ra) ib (r .rA), .s3⟩ :
          Transition Sec5State (RegConfig Sec5RegIdx (fun _ ↦ ℤ)) Sec5In (fun _ ↦ ℤ)
            Sec5Out sec5OutParam) ∈ sec5EFSM.transitions := by
        simp [sec5EFSM]
      exact EFSM.step_of_mem ht r v (by simp [hle])

/-- Every concrete step of `sec5EFSM` coincides with `sec5EvalStep`. -/
theorem sec5EFSM_step_eq_eval {cfg cfg' : Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ)}
    {inp : ConcreteIn Sec5In (fun _ ↦ ℤ)} {out : ConcreteOut Sec5Out sec5OutParam}
    (h : sec5EFSM.Step cfg (inp, out) cfg') :
    out = (sec5EvalStep cfg inp).1 ∧ cfg' = (sec5EvalStep cfg inp).2 := by
  rcases EFSM.step_iff.mp h with ⟨t, ht, hf⟩
  simp only [sec5EFSM, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf with
    | mk r v hg =>
      have hle : r .rb ≤ r .ra := of_decide_eq_true hg
      simp [sec5EvalStep, hle]
  · cases hf with
    | mk r v hg =>
      have hlt : r .ra < r .rb := of_decide_eq_true hg
      have hnle : ¬ r .rb ≤ r .ra := Int.not_le.mpr hlt
      simp [sec5EvalStep, hnle]
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf; exact ⟨rfl, rfl⟩
  · cases hf with
    | mk r v hg =>
      have hlt : v < r .ra := of_decide_eq_true hg
      simp [sec5EvalStep, hlt]
  · cases hf with
    | mk r v hg =>
      have hle : r .ra ≤ v := of_decide_eq_true hg
      have hnlt : ¬ v < r .ra := Int.not_lt.mpr hle
      simp [sec5EvalStep, hnlt]

/-- `sec5EFSM` is concretely deterministic and complete. -/
theorem sec5EFSM_deterministic_and_complete :
    sec5EFSM.Deterministic ∧ sec5EFSM.Complete := by
  refine ⟨?_, ?_⟩
  · rw [EFSM.deterministic_iff]
    intro cfg inp out₁ cfg₁' out₂ cfg₂' h₁ h₂
    rcases sec5EFSM_step_eq_eval h₁ with ⟨ho₁, hc₁⟩
    rcases sec5EFSM_step_eq_eval h₂ with ⟨ho₂, hc₂⟩
    exact ⟨ho₁.trans ho₂.symm, hc₁.trans hc₂.symm⟩
  · rw [EFSM.complete_iff]
    intro cfg inp
    exact ⟨(sec5EvalStep cfg inp).1, (sec5EvalStep cfg inp).2, sec5EFSM_step_eval cfg inp⟩

/-- **Formalization Note Witness 1 (`fig:ades-bb-2`, `main.tex:346, 953-954`)**:
The literal EFSM in `fig:ades-bb-2` is **not observable**: from `s₃` on input `b(0)`, both
guarded transitions (`0 < r_a` to `s₂` and `0 ≥ r_a` to `s₃`) emit the identical abstract output
`B` while landing in distinct control states `s₂ ≠ s₃`. -/
theorem sec5EFSM_not_observable : ¬ sec5EFSM.Observable := by
  intro hobs
  have h1 : sec5EFSM.Step (.s3, mkSec5Reg 1 0 0) (⟨.b, 0⟩, ⟨.B, ()⟩)
      (.s2, mkSec5Reg 1 0 0) := by
    simpa [sec5EvalStep, mkSec5Reg] using
      sec5EFSM_step_eval (.s3, mkSec5Reg 1 0 0) ⟨.b, 0⟩
  have h2 : sec5EFSM.Step (.s3, mkSec5Reg 0 0 0) (⟨.b, 0⟩, ⟨.B, ()⟩)
      (.s3, mkSec5Reg 0 0 0) := by
    simpa [sec5EvalStep, mkSec5Reg] using
      sec5EFSM_step_eval (.s3, mkSec5Reg 0 0 0) ⟨.b, 0⟩
  have heq := EFSM.observable_iff.mp hobs .s3 (mkSec5Reg 1 0 0) (mkSec5Reg 0 0 0)
    .b 0 0 .B () () .s2 (mkSec5Reg 1 0 0) .s3 (mkSec5Reg 0 0 0) h1 h2
  exact Sec5State.noConfusion heq

/-- Multi-step evaluator for `sec5EFSM`. -/
def sec5EvalWord (cfg : Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ)) :
    List (ConcreteIn Sec5In (fun _ ↦ ℤ)) →
      List (ConcreteOut Sec5Out sec5OutParam) × (Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ))
  | [] => ([], cfg)
  | x :: xs =>
    let step1 := sec5EvalStep cfg x
    let rest := sec5EvalWord step1.2 xs
    (step1.1 :: rest.1, rest.2)

/-- `sec5EvalWord` produces a genuine `EFSM.Exec` of `sec5EFSM`. -/
theorem sec5EFSM_exec_evalWord (cfg : Sec5State × RegConfig Sec5RegIdx (fun _ ↦ ℤ))
    (xs : List (ConcreteIn Sec5In (fun _ ↦ ℤ))) :
    sec5EFSM.Exec cfg xs (sec5EvalWord cfg xs).1 (sec5EvalWord cfg xs).2 := by
  induction xs generalizing cfg with
  | nil => exact EFSM.Exec.nil sec5EFSM cfg
  | cons x xs ih =>
    rw [sec5EvalWord, EFSM.exec_cons_iff]
    exact ⟨(sec5EvalStep cfg x).2, sec5EFSM_step_eval cfg x, ih (sec5EvalStep cfg x).2⟩

/-- The characterization word `b(0).a(0)` from Section 5 (`main.tex:957, 960`). -/
def sec5Word : List (ConcreteIn Sec5In (fun _ ↦ ℤ)) :=
  [⟨.b, 0⟩, ⟨.a, 0⟩]

/-- **Formalization Note Witness 2 (`fig:ades-bb-2`, `main.tex:957, 960`)**:
Executing `W = {b(0).a(0)}` from `s₃` produces abstract output `[B, A]` when `r_a ≤ 0` and
`[B, B]` when `r_a > 0` — confirming that `W` yields two register-dependent abstract outputs from
`s₃`, while refuting the literal `[A, B]` output written in the caption and prose at
`main.tex:957, 960`. -/
theorem sec5EFSM_W_from_s3_outputs (r : RegConfig Sec5RegIdx (fun _ ↦ ℤ)) :
    (r .ra ≤ 0 → sec5EFSM.runAbsOut sec5EFSM_deterministic_and_complete.2 (.s3, r) sec5Word =
      [.B, .A]) ∧
    (0 < r .ra → sec5EFSM.runAbsOut sec5EFSM_deterministic_and_complete.2 (.s3, r) sec5Word =
      [.B, .B]) ∧
    sec5EFSM.runAbsOut sec5EFSM_deterministic_and_complete.2 (.s3, r) sec5Word ≠ [.A, .B] := by
  have hrun := sec5EFSM.runAbsOut_eq_of_exec sec5EFSM_deterministic_and_complete.1
    sec5EFSM_deterministic_and_complete.2 (sec5EFSM_exec_evalWord (.s3, r) sec5Word)
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_, fun hAB ↦ ?_⟩
  · have hnlt : ¬ (0 : ℤ) < r .ra := Int.not_lt.mpr hle
    rw [hrun]
    simp [sec5Word, sec5EvalWord, sec5EvalStep, hnlt]
  · rw [hrun]
    simp [sec5Word, sec5EvalWord, sec5EvalStep, hlt]
  · rw [hrun] at hAB
    by_cases hlt : (0 : ℤ) < r .ra <;>
      simp [sec5Word, sec5EvalWord, sec5EvalStep, hlt] at hAB

/-- **Formalization Note Witness 3 (`fig:ades-bb-2`, `main.tex:962`)**:
Executing `W = {b(0).a(0)}` from `s₀` unconditionally produces abstract output `[B, A]` (via
`s₀ —b(0)/B→ s₃ —a(0)/A→ s₀`), rather than `[B, B]` as stated at `main.tex:962`. -/
theorem sec5EFSM_W_from_s0_outputs (r : RegConfig Sec5RegIdx (fun _ ↦ ℤ)) :
    sec5EFSM.runAbsOut sec5EFSM_deterministic_and_complete.2 (.s0, r) sec5Word = [.B, .A] := by
  have hrun := sec5EFSM.runAbsOut_eq_of_exec sec5EFSM_deterministic_and_complete.1
    sec5EFSM_deterministic_and_complete.2 (sec5EFSM_exec_evalWord (.s0, r) sec5Word)
  rw [hrun]
  simp [sec5Word, sec5EvalWord, sec5EvalStep]

end GuardTraversingExample

end Papers.arxiv_2406_07040

end
