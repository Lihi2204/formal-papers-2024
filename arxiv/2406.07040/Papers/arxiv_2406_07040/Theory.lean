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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2406_07040.Defs

import Mathlib.Data.Finset.Card

/-! # Tractability Theory: Register Homing, Characterization Sets, Replay, and Guard Discovery

Formalizes the mathematical properties underlying Sections 3–4 and Algorithms 1–3 of
*Learning EFSM Models with Registers in Guards* (`arXiv:2406.07040`, `main.tex:306-390, 523-547,
918, 1139-1230`):

- Register-projection invariance of abstract outputs and control states under guard and update
  closure (`EFSM.step_agree_of_closed`, `EFSM.exec_agree_of_closed`).
- Register-homing sequences (`IsRegisterHomingSeq`) and the homing-reset replay reachability
  theorem (`homing_replay_reachability`, `main.tex:918`), together with a sharpness counterexample
  (`homing_replay_fails_without_updatesClosed`) showing update closure on `R_g` is essential.
- Strong characterization sets (`IsCharSet`), the register-indexed inferred state space
  `Q ⊆ (W → O*) × R_w` (`CharState`), state injectivity (`charStateOf_state_injective`), and
  finiteness / cardinality bound `|Q_inf| ≤ |Q_SUL| * |ReachRw|` (`inferredStates_finite`,
  `inferredStates_ncard_le`, `main.tex:356, 534`).
- Premature transfer and guarded-transition discovery soundness
  (`transfer_exact_or_discovers_guard`, `guard_depends_on_registers_of_same_concrete_input`,
  Algorithm 3 `main.tex:1205-1218`).
-/

public section

namespace Papers.arxiv_2406_07040

/-! ## Register-Projection Invariance -/

section RegisterInvariance

variable {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}

private theorem step_same_transition_of_guardsRespect
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO} {S : Set Idx}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect S)
    {s s₁' s₂' : Q} {r₁ r₂ r₁' r₂' : RegConfig Idx Dom}
    {inp : ConcreteIn I PI} {out₁ out₂ : ConcreteOut O PO}
    (hreq : r₁.restrict S = r₂.restrict S)
    (h₁ : M.Step (s, r₁) (inp, out₁) (s₁', r₁'))
    (h₂ : M.Step (s, r₂) (inp, out₂) (s₂', r₂')) :
    abstractOut out₁ = abstractOut out₂ ∧ s₁' = s₂' ∧
      ∃ t ∈ M.transitions, ∃ v : PI t.inSym,
        t.guard v r₁ = true ∧ t.guard v r₂ = true ∧
          r₁' = t.updFun v r₁ ∧ r₂' = t.updFun v r₂ := by
  rcases EFSM.step_iff.mp h₁ with ⟨t, ht, hf₁⟩
  cases hf₁ with
  | mk _ v hg₁ =>
    have hg₂ : t.guard v r₂ = true := by
      rw [← EFSM.guardsRespect_iff.mp hgrd t ht v r₁ r₂ hreq]
      exact hg₁
    have hstep₂ : M.Step (t.src, r₂) (⟨t.inSym, v⟩, ⟨t.outSym, t.outFun v r₂⟩)
        (t.tgt, t.updFun v r₂) := EFSM.step_of_mem ht r₂ v hg₂
    rcases EFSM.deterministic_iff.mp hdet (t.src, r₂) ⟨t.inSym, v⟩
        out₂ (s₂', r₂') ⟨t.outSym, t.outFun v r₂⟩ (t.tgt, t.updFun v r₂) h₂ hstep₂ with
      ⟨hout, hcfg⟩
    rcases Prod.mk.inj hcfg with ⟨hs, hr⟩
    refine ⟨?_, hs.symm, t, ht, v, hg₁, hg₂, rfl, hr⟩
    rw [hout]
    simp

/-- Under determinism, guard respect for `S`, and update closure on `S`, executing any single
concrete input from the same control state and `S`-equivalent register configurations produces the
same abstract output, the same next control state, and `S`-equivalent successor registers. -/
theorem EFSM.step_agree_of_closed {M : EFSM Q (RegConfig Idx Dom) I PI O PO} {S : Set Idx}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect S) (hupd : M.UpdatesClosed S)
    {s s₁' s₂' : Q} {r₁ r₂ r₁' r₂' : RegConfig Idx Dom}
    {inp : ConcreteIn I PI} {out₁ out₂ : ConcreteOut O PO}
    (hreq : r₁.restrict S = r₂.restrict S)
    (h₁ : M.Step (s, r₁) (inp, out₁) (s₁', r₁'))
    (h₂ : M.Step (s, r₂) (inp, out₂) (s₂', r₂')) :
    abstractOut out₁ = abstractOut out₂ ∧ s₁' = s₂' ∧
      r₁'.restrict S = r₂'.restrict S := by
  rcases step_same_transition_of_guardsRespect hdet hgrd hreq h₁ h₂ with
    ⟨hout, hs, t, ht, v, hg₁, hg₂, hr₁, hr₂⟩
  refine ⟨hout, hs, ?_⟩
  rw [hr₁, hr₂]
  exact EFSM.updatesClosed_iff.mp hupd t ht v r₁ r₂ hreq hg₁ hg₂

/-- Multi-step extension of `EFSM.step_agree_of_closed`: executing any concrete input word from
the same control state and `S`-equivalent registers produces the same abstract output word, final
control state, and final `S`-projection. -/
theorem EFSM.exec_agree_of_closed {M : EFSM Q (RegConfig Idx Dom) I PI O PO} {S : Set Idx}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect S) (hupd : M.UpdatesClosed S)
    {s s₁' s₂' : Q} {r₁ r₂ r₁' r₂' : RegConfig Idx Dom}
    {xs : List (ConcreteIn I PI)} {ys₁ ys₂ : List (ConcreteOut O PO)}
    (hreq : r₁.restrict S = r₂.restrict S)
    (h₁ : M.Exec (s, r₁) xs ys₁ (s₁', r₁'))
    (h₂ : M.Exec (s, r₂) xs ys₂ (s₂', r₂')) :
    abstractOutWord ys₁ = abstractOutWord ys₂ ∧ s₁' = s₂' ∧
      r₁'.restrict S = r₂'.restrict S := by
  induction xs generalizing s r₁ r₂ ys₁ ys₂ with
  | nil =>
    cases ys₁ with
    | nil =>
      cases ys₂ with
      | nil =>
        rw [EFSM.exec_nil_iff] at h₁ h₂
        rcases Prod.mk.inj h₁ with ⟨hs₁, hr₁⟩
        rcases Prod.mk.inj h₂ with ⟨hs₂, hr₂⟩
        subst hs₁ hs₂ hr₁ hr₂
        exact ⟨rfl, rfl, hreq⟩
      | cons _ _ => exact absurd h₂.length_eq (by simp)
    | cons _ _ => exact absurd h₁.length_eq (by simp)
  | cons x xs ih =>
    cases ys₁ with
    | nil => exact absurd h₁.length_eq (by simp)
    | cons y₁ ys₁ =>
      cases ys₂ with
      | nil => exact absurd h₂.length_eq (by simp)
      | cons y₂ ys₂ =>
        rw [EFSM.exec_cons_iff] at h₁ h₂
        rcases h₁ with ⟨⟨sa₁, ra₁⟩, hst₁, hrem₁⟩
        rcases h₂ with ⟨⟨sa₂, ra₂⟩, hst₂, hrem₂⟩
        rcases EFSM.step_agree_of_closed hdet hgrd hupd hreq hst₁ hst₂ with
          ⟨hy, hsa, hra⟩
        subst hsa
        rcases ih hra hrem₁ hrem₂ with ⟨hys, hs', hr'⟩
        exact ⟨by simp [hy, hys], hs', hr'⟩

/-- A concrete input word `w` is `S`-invariant for `M` if its abstract output sequence depends only
on the starting control state and the restriction of the registers to `S` (modeling `R_w` in
`main.tex:356`). -/
def EFSM.WordInvariantOn (S : Set Idx) (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (w : List (ConcreteIn I PI)) : Prop :=
  ∀ s r₁ r₂ ys₁ ys₂ cfg₁' cfg₂',
    r₁.restrict S = r₂.restrict S →
    M.Exec (s, r₁) w ys₁ cfg₁' →
    M.Exec (s, r₂) w ys₂ cfg₂' →
    abstractOutWord ys₁ = abstractOutWord ys₂

/-- Characterization of `EFSM.WordInvariantOn`. -/
theorem EFSM.wordInvariantOn_iff {S : Set Idx} {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    {w : List (ConcreteIn I PI)} :
    M.WordInvariantOn S w ↔
      ∀ s r₁ r₂ ys₁ ys₂ cfg₁' cfg₂',
        r₁.restrict S = r₂.restrict S →
        M.Exec (s, r₁) w ys₁ cfg₁' →
        M.Exec (s, r₂) w ys₂ cfg₂' →
        abstractOutWord ys₁ = abstractOutWord ys₂ :=
  Iff.rfl

/-- Guard respect and update closure on `S` imply `S`-invariance for every concrete input word. -/
theorem EFSM.wordInvariantOn_of_closed {M : EFSM Q (RegConfig Idx Dom) I PI O PO} {S : Set Idx}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect S) (hupd : M.UpdatesClosed S)
    (w : List (ConcreteIn I PI)) : M.WordInvariantOn S w := by
  intro s r₁ r₂ ys₁ ys₂ ⟨s₁', r₁'⟩ ⟨s₂', r₂'⟩ hreq h₁ h₂
  exact (EFSM.exec_agree_of_closed hdet hgrd hupd hreq h₁ h₂).1

/-- For any single-symbol word `[x]`, guard respect on `S` alone implies `S`-invariance (without
requiring update closure on `S`). -/
theorem EFSM.wordInvariantOn_single_of_guardsRespect
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO} {S : Set Idx}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect S) (x : ConcreteIn I PI) :
    M.WordInvariantOn S [x] := by
  intro s r₁ r₂ ys₁ ys₂ cfg₁' cfg₂' hreq h₁ h₂
  cases ys₁ with
  | nil => exact absurd h₁.length_eq (by simp)
  | cons y₁ tl₁ =>
    cases tl₁ with
    | cons _ _ => exact absurd h₁.length_eq (by simp)
    | nil =>
      cases ys₂ with
      | nil => exact absurd h₂.length_eq (by simp)
      | cons y₂ tl₂ =>
        cases tl₂ with
        | cons _ _ => exact absurd h₂.length_eq (by simp)
        | nil =>
          rw [EFSM.exec_cons_iff] at h₁ h₂
          rcases h₁ with ⟨⟨sa₁, ra₁⟩, hs₁, _⟩
          rcases h₂ with ⟨⟨sa₂, ra₂⟩, hs₂, _⟩
          have hy := (step_same_transition_of_guardsRespect hdet hgrd hreq hs₁ hs₂).1
          simp [hy]

end RegisterInvariance

/-! ## Register-Homing Sequences and Replay Reachability (`main.tex:351, 542, 918, 1240`) -/

section HomingReplay

variable {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}

/-- A non-empty concrete input sequence `h ∈ I₁⁺` is a register-homing sequence for `M` with
respect to guard registers `Rg` if observing the same abstract output sequence `η = π(a)` after
executing `h` uniquely determines both the reached control state and the `Rg`-register
projection (`main.tex:351, 534, 542, 1240`). -/
def IsRegisterHomingSeq (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (Rg : Set Idx) (h : List (ConcreteIn I PI)) : Prop :=
  h ≠ [] ∧
  ∀ s₁ r₁ s₂ r₂ ys₁ ys₂ s₁' r₁' s₂' r₂',
    M.Exec (s₁, r₁) h ys₁ (s₁', r₁') →
    M.Exec (s₂, r₂) h ys₂ (s₂', r₂') →
    abstractOutWord ys₁ = abstractOutWord ys₂ →
    s₁' = s₂' ∧ r₁'.restrict Rg = r₂'.restrict Rg

/-- Characterization of `IsRegisterHomingSeq`. -/
theorem isRegisterHomingSeq_iff {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    {Rg : Set Idx} {h : List (ConcreteIn I PI)} :
    IsRegisterHomingSeq M Rg h ↔
      h ≠ [] ∧
      ∀ s₁ r₁ s₂ r₂ ys₁ ys₂ s₁' r₁' s₂' r₂',
        M.Exec (s₁, r₁) h ys₁ (s₁', r₁') →
        M.Exec (s₂, r₂) h ys₂ (s₂', r₂') →
        abstractOutWord ys₁ = abstractOutWord ys₂ →
        s₁' = s₂' ∧ r₁'.restrict Rg = r₂'.restrict Rg :=
  Iff.rfl

/-- A synchronizing/resetting sequence that always lands in a fixed `(s*, r_g*)` regardless of
starting configuration is in particular a register-homing sequence (`main.tex:542`). -/
theorem isRegisterHomingSeq_of_resetting {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    {Rg : Set Idx} {h : List (ConcreteIn I PI)} (hne : h ≠ [])
    (sTarget : Q) (rgTarget : (i : Rg) → Dom i.1)
    (hreset : ∀ s r ys s' r', M.Exec (s, r) h ys (s', r') →
      s' = sTarget ∧ r'.restrict Rg = rgTarget) :
    IsRegisterHomingSeq M Rg h := by
  refine ⟨hne, fun s₁ r₁ s₂ r₂ ys₁ ys₂ s₁' r₁' s₂' r₂' he₁ he₂ _ ↦ ?_⟩
  rcases hreset s₁ r₁ ys₁ s₁' r₁' he₁ with ⟨hs₁, hr₁⟩
  rcases hreset s₂ r₂ ys₂ s₂' r₂' he₂ with ⟨hs₂, hr₂⟩
  exact ⟨hs₁.trans hs₂.symm, hr₁.trans hr₂.symm⟩

/-- **Homing-Reset Replay Reachability Theorem (`main.tex:918`)**:
If `h` is a register-homing sequence resetting `Rg`, guards respect `Rg`, and updates on `Rg` are
closed, then any configuration `(s', r'|_Rg)` reached by executing a concrete sequence `α` after a
homing tail `h/η` is deterministically re-reached (with the exact same abstract output sequence)
whenever `α` is replayed after any subsequent homing execution yielding the same abstract output
`η`. -/
theorem homing_replay_reachability {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    {Rg : Set Idx} {h α : List (ConcreteIn I PI)}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect Rg) (hupd : M.UpdatesClosed Rg)
    (hhom : IsRegisterHomingSeq M Rg h)
    {s₁ s₂ sh₁ sh₂ s₁' s₂' : Q}
    {r₁ r₂ rh₁ rh₂ r₁' r₂' : RegConfig Idx Dom}
    {a₁ a₂ β₁ β₂ : List (ConcreteOut O PO)}
    (hh₁ : M.Exec (s₁, r₁) h a₁ (sh₁, rh₁))
    (hh₂ : M.Exec (s₂, r₂) h a₂ (sh₂, rh₂))
    (hη : abstractOutWord a₁ = abstractOutWord a₂)
    (hα₁ : M.Exec (sh₁, rh₁) α β₁ (s₁', r₁'))
    (hα₂ : M.Exec (sh₂, rh₂) α β₂ (s₂', r₂')) :
    sh₁ = sh₂ ∧ rh₁.restrict Rg = rh₂.restrict Rg ∧
      abstractOutWord β₁ = abstractOutWord β₂ ∧
      s₁' = s₂' ∧ r₁'.restrict Rg = r₂'.restrict Rg := by
  rcases hhom.2 s₁ r₁ s₂ r₂ a₁ a₂ sh₁ rh₁ sh₂ rh₂ hh₁ hh₂ hη with ⟨hsh, hrh⟩
  subst hsh
  rcases EFSM.exec_agree_of_closed hdet hgrd hupd hrh hα₁ hα₂ with ⟨hβ, hs', hr'⟩
  exact ⟨rfl, hrh, hβ, hs', hr'⟩

end HomingReplay

/-! ### Sharpness of `UpdatesClosed Rg` for Homing Replay -/

section ReplaySharpness

private def replayDom : Fin 2 → Type := fun _ ↦ Bool

private def replayEFSM :
    EFSM Unit (RegConfig (Fin 2) replayDom) (Fin 3) (fun _ ↦ Unit) Bool (fun _ ↦ Unit) where
  transitions :=
    [ { src := (), inSym := 0, outSym := false
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ fun i ↦ if i = 0 then false else r i
        tgt := () },
      { src := (), inSym := 1, outSym := false
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ fun i ↦ if i = 0 then r 1 else r i
        tgt := () },
      { src := (), inSym := 2, outSym := false
        guard := fun _ r ↦ !(r 0)
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := () },
      { src := (), inSym := 2, outSym := true
        guard := fun _ r ↦ r 0
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := () } ]

private theorem replayEFSM_deterministic : replayEFSM.Deterministic := by
  rw [EFSM.deterministic_iff]
  intro ⟨s, r⟩ ⟨x, v⟩ out₁ cfg₁' out₂ cfg₂' h₁ h₂
  rcases EFSM.step_iff.mp h₁ with ⟨t₁, ht₁, hf₁⟩
  rcases EFSM.step_iff.mp h₂ with ⟨t₂, ht₂, hf₂⟩
  simp only [replayEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl <;>
    cases hf₁ <;> cases hf₂ <;> simp_all

private theorem replayEFSM_guardsRespect :
    replayEFSM.GuardsRespect ({(0 : Fin 2)} : Set (Fin 2)) := by
  rw [EFSM.guardsRespect_iff]
  intro t ht v r₁ r₂ hreq
  have h0 : r₁ 0 = r₂ 0 := (RegConfig.restrict_eq_iff.mp hreq) 0 (by simp)
  simp only [replayEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact congrArg Bool.not h0
  · exact h0

private theorem replayEFSM_isHoming :
    IsRegisterHomingSeq replayEFSM ({(0 : Fin 2)} : Set (Fin 2)) [⟨0, ()⟩] := by
  refine isRegisterHomingSeq_of_resetting (by simp) () (fun _ ↦ false) ?_
  intro s r ys s' r' hexec
  cases ys with
  | nil => exact absurd hexec.length_eq (by simp)
  | cons y tl =>
    cases tl with
    | cons _ _ => exact absurd hexec.length_eq (by simp)
    | nil =>
      rw [EFSM.exec_cons_iff] at hexec
      rcases hexec with ⟨c₁, hstep, hnil⟩
      rw [EFSM.exec_nil_iff] at hnil
      subst hnil
      rcases EFSM.step_iff.mp hstep with ⟨t, ht, hf⟩
      simp only [replayEFSM, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> cases hf
      refine ⟨rfl, ?_⟩
      funext ⟨i, hi⟩
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simp only [RegConfig.restrict_apply, ↓reduceIte]
      rfl

/-- **Sharpness witness for `homing_replay_reachability`**:
Without `UpdatesClosed Rg` (when a register in `Rg` is updated using a register outside `Rg` that
`h` does not reset), two runs producing the identical homing abstract output and landing in the
identical `(s, r|_Rg)` configuration can diverge when replaying the exact same concrete input
sequence `α`. -/
theorem homing_replay_fails_without_updatesClosed :
    ∃ (M : EFSM Unit (RegConfig (Fin 2) (fun _ ↦ Bool)) (Fin 3) (fun _ ↦ Unit)
        Bool (fun _ ↦ Unit))
      (Rg : Set (Fin 2)) (h α : List (ConcreteIn (Fin 3) (fun _ ↦ Unit))),
      M.Deterministic ∧ M.GuardsRespect Rg ∧ IsRegisterHomingSeq M Rg h ∧
      ∃ r₁ r₂ rh₁ rh₂ r₁' r₂' a₁ a₂ β₁ β₂,
        M.Exec ((), r₁) h a₁ ((), rh₁) ∧
        M.Exec ((), r₂) h a₂ ((), rh₂) ∧
        abstractOutWord a₁ = abstractOutWord a₂ ∧
        M.Exec ((), rh₁) α β₁ ((), r₁') ∧
        M.Exec ((), rh₂) α β₂ ((), r₂') ∧
        abstractOutWord β₁ ≠ abstractOutWord β₂ := by
  refine ⟨replayEFSM, {(0 : Fin 2)}, [⟨0, ()⟩], [⟨1, ()⟩, ⟨2, ()⟩],
    replayEFSM_deterministic, replayEFSM_guardsRespect, replayEFSM_isHoming, ?_⟩
  let tHome : Transition Unit (RegConfig (Fin 2) replayDom) (Fin 3) (fun _ ↦ Unit)
      Bool (fun _ ↦ Unit) :=
    { src := (), inSym := 0, outSym := false, guard := fun _ _ ↦ true,
      outFun := fun _ _ ↦ (), updFun := fun _ r i ↦ if i = 0 then false else r i, tgt := () }
  let tLeak : Transition Unit (RegConfig (Fin 2) replayDom) (Fin 3) (fun _ ↦ Unit)
      Bool (fun _ ↦ Unit) :=
    { src := (), inSym := 1, outSym := false, guard := fun _ _ ↦ true,
      outFun := fun _ _ ↦ (), updFun := fun _ r i ↦ if i = 0 then r 1 else r i, tgt := () }
  have htHome : tHome ∈ replayEFSM.transitions := by simp [replayEFSM, tHome]
  have htLeak : tLeak ∈ replayEFSM.transitions := by simp [replayEFSM, tLeak]
  let r₁ : RegConfig (Fin 2) replayDom := fun _ ↦ false
  let r₂ : RegConfig (Fin 2) replayDom := fun i ↦ decide (i = 1)
  have h1 : replayEFSM.Exec ((), r₁) [⟨0, ()⟩] [⟨false, ()⟩]
      ((), fun i ↦ if i = 0 then false else r₁ i) :=
    EFSM.Exec.single (EFSM.step_of_mem htHome r₁ () rfl)
  have h2 : replayEFSM.Exec ((), r₂) [⟨0, ()⟩] [⟨false, ()⟩]
      ((), fun i ↦ if i = 0 then false else r₂ i) :=
    EFSM.Exec.single (EFSM.step_of_mem htHome r₂ () rfl)
  let rh₁ : RegConfig (Fin 2) replayDom := fun i ↦ if i = 0 then false else r₁ i
  let rh₂ : RegConfig (Fin 2) replayDom := fun i ↦ if i = 0 then false else r₂ i
  let rm₁ : RegConfig (Fin 2) replayDom := fun i ↦ if i = 0 then rh₁ 1 else rh₁ i
  let rm₂ : RegConfig (Fin 2) replayDom := fun i ↦ if i = 0 then rh₂ 1 else rh₂ i
  have hleak₁ : replayEFSM.Step ((), rh₁) (⟨1, ()⟩, ⟨false, ()⟩) ((), rm₁) :=
    EFSM.step_of_mem htLeak rh₁ () rfl
  have hleak₂ : replayEFSM.Step ((), rh₂) (⟨1, ()⟩, ⟨false, ()⟩) ((), rm₂) :=
    EFSM.step_of_mem htLeak rh₂ () rfl
  have htest₁ : replayEFSM.Step ((), rm₁) (⟨2, ()⟩, ⟨false, ()⟩) ((), rm₁) := by
    have ht : (⟨(), 2, false, fun _ r ↦ !(r 0), fun _ _ ↦ (), fun _ r ↦ r, ()⟩ :
        Transition Unit (RegConfig (Fin 2) replayDom) (Fin 3) (fun _ ↦ Unit)
          Bool (fun _ ↦ Unit)) ∈ replayEFSM.transitions := by
      simp [replayEFSM]
    exact EFSM.step_of_mem ht rm₁ () (by simp [rm₁, rh₁, r₁])
  have htest₂ : replayEFSM.Step ((), rm₂) (⟨2, ()⟩, ⟨true, ()⟩) ((), rm₂) := by
    have ht : (⟨(), 2, true, fun _ r ↦ r 0, fun _ _ ↦ (), fun _ r ↦ r, ()⟩ :
        Transition Unit (RegConfig (Fin 2) replayDom) (Fin 3) (fun _ ↦ Unit)
          Bool (fun _ ↦ Unit)) ∈ replayEFSM.transitions := by
      simp [replayEFSM]
    exact EFSM.step_of_mem ht rm₂ () (by simp [rm₂, rh₂, r₂])
  have hα₁ : replayEFSM.Exec ((), rh₁) [⟨1, ()⟩, ⟨2, ()⟩]
      [⟨false, ()⟩, ⟨false, ()⟩] ((), rm₁) :=
    EFSM.exec_cons_iff.mpr ⟨((), rm₁), hleak₁, EFSM.Exec.single htest₁⟩
  have hα₂ : replayEFSM.Exec ((), rh₂) [⟨1, ()⟩, ⟨2, ()⟩]
      [⟨false, ()⟩, ⟨true, ()⟩] ((), rm₂) :=
    EFSM.exec_cons_iff.mpr ⟨((), rm₂), hleak₂, EFSM.Exec.single htest₂⟩
  exact ⟨r₁, r₂, rh₁, rh₂, rm₁, rm₂, [⟨false, ()⟩], [⟨false, ()⟩],
    [⟨false, ()⟩, ⟨false, ()⟩], [⟨false, ()⟩, ⟨true, ()⟩],
    h1, h2, rfl, hα₁, hα₂, by simp⟩

end ReplaySharpness

/-! ## Strong Characterization Set `W` and Inferred State Space (`main.tex:351, 356, 534`) -/

section CharStateTheory

variable {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}

/-- A set of concrete input sequences `W` is a strong characterization set for `M` relative to
register subset `Rw` if every `w ∈ W` has `Rw`-invariant abstract outputs and any two distinct
control states are separated by some `w ∈ W` when tested from the same register configuration
(`main.tex:351, 356, 534`). -/
def IsCharSet (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (Rw : Set Idx) (W : Set (List (ConcreteIn I PI))) : Prop :=
  (∀ w ∈ W, M.WordInvariantOn Rw w) ∧
  (∀ s₁ s₂ r, s₁ ≠ s₂ → ∃ w ∈ W,
    ∀ ys₁ cfg₁' ys₂ cfg₂',
      M.Exec (s₁, r) w ys₁ cfg₁' →
      M.Exec (s₂, r) w ys₂ cfg₂' →
      abstractOutWord ys₁ ≠ abstractOutWord ys₂)

/-- Characterization of `IsCharSet`. -/
theorem isCharSet_iff {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))} :
    IsCharSet M Rw W ↔
      (∀ w ∈ W, M.WordInvariantOn Rw w) ∧
      (∀ s₁ s₂ r, s₁ ≠ s₂ → ∃ w ∈ W,
        ∀ ys₁ cfg₁' ys₂ cfg₂',
          M.Exec (s₁, r) w ys₁ cfg₁' →
          M.Exec (s₂, r) w ys₂ cfg₂' →
          abstractOutWord ys₁ ≠ abstractOutWord ys₂) :=
  Iff.rfl

/-- An inferred state `(c, r_w) ∈ (W → O*) × R_w` of the register-aware `ehW` control NFSM
(`main.tex:534`: `Q ⊂ 2^{W → O^+} × R_w`). -/
@[ext]
structure CharState (Idx : Type*) (Dom : Idx → Type*) (Rw : Set Idx)
    (I : Type*) (PI : I → Type*) (O : Type*) (W : Set (List (ConcreteIn I PI))) where
  /-- Abstract output response function `W → O*`. -/
  char : W → List O
  /-- Reference `R_w` register configuration at which `W` was evaluated. -/
  regW : (i : Rw) → Dom i.1

/-- Canonical inferred state `(char_W(s, r), r|_Rw)` associated to an SUL configuration
`(s, r)`. -/
noncomputable def EFSM.charStateOf (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (s : Q) (r : RegConfig Idx Dom) : CharState Idx Dom Rw I PI O W where
  char w := M.runAbsOut hcomp (s, r) w.1
  regW := r.restrict Rw

@[simp]
theorem EFSM.charStateOf_char (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (s : Q) (r : RegConfig Idx Dom) (w : W) :
    (M.charStateOf hcomp Rw W s r).char w = M.runAbsOut hcomp (s, r) w.1 := by
  rfl

@[simp]
theorem EFSM.charStateOf_regW (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (s : Q) (r : RegConfig Idx Dom) :
    (M.charStateOf hcomp Rw W s r).regW = r.restrict Rw := by
  rfl

/-- Two configurations of the same control state with equal `R_w`-projection yield the exact same
`CharState` whenever every `w ∈ W` is `R_w`-invariant. -/
theorem EFSM.charStateOf_eq_of_rw_eq {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    (hinv : ∀ w ∈ W, M.WordInvariantOn Rw w)
    {s : Q} {r₁ r₂ : RegConfig Idx Dom} (hreq : r₁.restrict Rw = r₂.restrict Rw) :
    M.charStateOf hcomp Rw W s r₁ = M.charStateOf hcomp Rw W s r₂ := by
  refine CharState.ext (funext fun w ↦ ?_) hreq
  simp only [EFSM.charStateOf, EFSM.runAbsOut_eq_abstractOutWord]
  exact hinv w.1 w.2 s r₁ r₂ _ _ _ _ hreq
    (M.exec_runOut_runCfg hcomp (s, r₁) w.1) (M.exec_runOut_runCfg hcomp (s, r₂) w.1)

/-- **State Identification Injectivity Theorem (`main.tex:534`)**:
If `W` is a strong characterization set for `M` with respect to `Rw`, then `charStateOf`
uniquely identifies the underlying SUL control state `s` (as well as the `Rw`-projection). -/
theorem EFSM.charStateOf_state_injective {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    (hW : IsCharSet M Rw W) {s₁ s₂ : Q} {r₁ r₂ : RegConfig Idx Dom}
    (heq : M.charStateOf hcomp Rw W s₁ r₁ = M.charStateOf hcomp Rw W s₂ r₂) :
    s₁ = s₂ ∧ r₁.restrict Rw = r₂.restrict Rw := by
  have hreq : r₁.restrict Rw = r₂.restrict Rw := congrArg CharState.regW heq
  refine ⟨?_, hreq⟩
  by_contra hne
  rcases hW.2 s₁ s₂ r₁ hne with ⟨w, hw, hsep⟩
  have hchar : M.runAbsOut hcomp (s₁, r₁) w = M.runAbsOut hcomp (s₂, r₂) w :=
    congrFun (congrArg CharState.char heq) ⟨w, hw⟩
  rw [EFSM.runAbsOut_eq_abstractOutWord, EFSM.runAbsOut_eq_abstractOutWord] at hchar
  have hinv : abstractOutWord (M.runOut hcomp (s₂, r₁) w) =
      abstractOutWord (M.runOut hcomp (s₂, r₂) w) :=
    hW.1 w hw s₂ r₁ r₂ _ _ _ _ hreq
      (M.exec_runOut_runCfg hcomp (s₂, r₁) w) (M.exec_runOut_runCfg hcomp (s₂, r₂) w)
  exact hsep _ _ _ _ (M.exec_runOut_runCfg hcomp (s₁, r₁) w)
    (M.exec_runOut_runCfg hcomp (s₂, r₁) w) (hchar.trans hinv.symm)

/-- The set of inferred `CharState`s reachable over a subset `ReachRw` of `R_w`-configurations. -/
def EFSM.inferredStates (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (ReachRw : Set ((i : Rw) → Dom i.1)) : Set (CharState Idx Dom Rw I PI O W) :=
  { q | ∃ s r, r.restrict Rw ∈ ReachRw ∧ q = M.charStateOf hcomp Rw W s r }

/-- **Finiteness and Cardinality Bound on the Inferred State Space (`main.tex:356, 534`)**:
When `Q` is finite and the set `ReachRw` of reachable `R_w`-configurations is finite, the inferred
state space `Q_inf ⊆ (W → O*) × R_w` is finite with cardinality at most `|Q| * |ReachRw|`. -/
theorem EFSM.inferredStates_finite_and_ncard_le {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    (hinv : ∀ w ∈ W, M.WordInvariantOn Rw w)
    [Finite Q] {ReachRw : Set ((i : Rw) → Dom i.1)} (hfin : ReachRw.Finite) :
    (M.inferredStates hcomp Rw W ReachRw).Finite ∧
      (M.inferredStates hcomp Rw W ReachRw).ncard ≤ Nat.card Q * ReachRw.ncard := by
  classical
  let f : Q × ((i : Rw) → Dom i.1) → Option (CharState Idx Dom Rw I PI O W) := fun p ↦
    if h : ∃ r : RegConfig Idx Dom, r.restrict Rw = p.2 then
      some (M.charStateOf hcomp Rw W p.1 h.choose)
    else none
  have hsub :
      (some '' M.inferredStates hcomp Rw W ReachRw) ⊆ f '' ((Set.univ : Set Q) ×ˢ ReachRw) := by
    rintro _ ⟨q, ⟨s, r, hr, rfl⟩, rfl⟩
    refine ⟨(s, r.restrict Rw), ⟨trivial, hr⟩, ?_⟩
    have hex : ∃ r' : RegConfig Idx Dom, r'.restrict Rw = r.restrict Rw := ⟨r, rfl⟩
    simp only [f, dite_eq_left, hex]
    exact congrArg some (M.charStateOf_eq_of_rw_eq hcomp hinv hex.choose_spec)
  have hprodFin : ((Set.univ : Set Q) ×ˢ ReachRw).Finite := Set.finite_univ.prod hfin
  have himgFin : (f '' ((Set.univ : Set Q) ×ˢ ReachRw)).Finite := hprodFin.image f
  have hsomeFin : (some '' M.inferredStates hcomp Rw W ReachRw).Finite := himgFin.subset hsub
  have hqFin : (M.inferredStates hcomp Rw W ReachRw).Finite :=
    hsomeFin.of_finite_image (fun _ _ _ _ h ↦ Option.some.inj h)
  refine ⟨hqFin, ?_⟩
  calc
    (M.inferredStates hcomp Rw W ReachRw).ncard
        = (some '' M.inferredStates hcomp Rw W ReachRw).ncard :=
          (Set.ncard_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (f '' ((Set.univ : Set Q) ×ˢ ReachRw)).ncard := Set.ncard_le_ncard hsub himgFin
    _ ≤ ((Set.univ : Set Q) ×ˢ ReachRw).ncard := Set.ncard_image_le hprodFin
    _ = (Set.univ : Set Q).ncard * ReachRw.ncard := Set.ncard_prod
    _ = Nat.card Q * ReachRw.ncard := by rw [Set.ncard_univ]

end CharStateTheory

/-! ## Premature Transfer and Guard Discovery Soundness (Algorithm 3, `main.tex:1205-1218`) -/

section TransferGuardDiscovery

variable {Q Q' Reg I O : Type*} {PI : I → Type*} {PO : O → Type*}

/-- Abstract I/O sequence `π(α)` extracted from a planned transfer sequence `α ∈ (I × O)*`
(`main.tex:1154`). -/
def plannedAbstract (α : List (ConcreteIn I PI × O)) : List (I × O) :=
  α.map (fun p ↦ (abstractIn p.1, p.2))

/-- Concrete input sequence extracted from a planned transfer sequence `α`. -/
def plannedInputs (α : List (ConcreteIn I PI × O)) : List (ConcreteIn I PI) :=
  α.map Prod.fst

/-- Expected abstract output sequence `π_o(α)` extracted from a planned transfer sequence `α`. -/
def plannedOutputs (α : List (ConcreteIn I PI × O)) : List O :=
  α.map Prod.snd

@[simp]
theorem plannedAbstract_nil :
    plannedAbstract ([] : List (ConcreteIn I PI × O)) = [] := by
  rfl

@[simp]
theorem plannedAbstract_cons (p : ConcreteIn I PI × O) (α : List (ConcreteIn I PI × O)) :
    plannedAbstract (p :: α) = (abstractIn p.1, p.2) :: plannedAbstract α := by
  rfl

@[simp]
theorem plannedInputs_nil :
    plannedInputs ([] : List (ConcreteIn I PI × O)) = [] := by
  rfl

@[simp]
theorem plannedInputs_cons (p : ConcreteIn I PI × O) (α : List (ConcreteIn I PI × O)) :
    plannedInputs (p :: α) = p.1 :: plannedInputs α := by
  rfl

@[simp]
theorem plannedOutputs_nil :
    plannedOutputs ([] : List (ConcreteIn I PI × O)) = [] := by
  rfl

@[simp]
theorem plannedOutputs_cons (p : ConcreteIn I PI × O) (α : List (ConcreteIn I PI × O)) :
    plannedOutputs (p :: α) = p.2 :: plannedOutputs α := by
  rfl

/-- **Premature Transfer / Guard Discovery Soundness Theorem (Algorithm 3, `main.tex:1205-1218`)**:
Suppose a planned transfer sequence `α` leads from `q` to `q'` in a transition-sound sampled FSM
`S` for an observable SUL `M`. When executing `plannedInputs α` from `(φ q, r)` produces concrete
outputs `β` ending in `(sEnd, rEnd)`, either:
1. every abstract output matches `plannedOutputs α` and the SUL arrives at `φ q'`, or
2. at the first differing position `α = α₁ ++ (X, o) :: α₂` (`β = β₁ ++ Y :: β₂` with
   `abstractOut Y ≠ o`), the SUL is guaranteed to be at `φ q₁` (`q₁ = Δ*(q, π(α₁))`) right before
   step `X`, and `(φ q₁, abstractIn X)` admits both abstract outputs `o` and `abstractOut Y` —
   certifying a guarded transition at `φ q₁`. -/
theorem transfer_exact_or_discovers_guard
    {M : EFSM Q' Reg I PI O PO} {φ : Q → Q'} {S : SampledFSM Q Reg I PI O PO}
    (hobs : M.Observable) (htr : S.TransitionSound M φ)
    {q q' : Q} {r rEnd : Reg} {sEnd : Q'}
    {α : List (ConcreteIn I PI × O)} {β : List (ConcreteOut O PO)}
    (hplan : S.control.deltaStar q (plannedAbstract α) = some q')
    (hexec : M.Exec (φ q, r) (plannedInputs α) β (sEnd, rEnd)) :
    (abstractOutWord β = plannedOutputs α ∧ sEnd = φ q') ∨
    (∃ (α₁ α₂ : List (ConcreteIn I PI × O)) (X : ConcreteIn I PI) (o : O)
      (β₁ β₂ : List (ConcreteOut O PO)) (Y : ConcreteOut O PO)
      (q₁ : Q) (r₁ r₂ : Reg) (s₂ : Q'),
        α = α₁ ++ (X, o) :: α₂ ∧
        β = β₁ ++ Y :: β₂ ∧
        abstractOutWord β₁ = plannedOutputs α₁ ∧
        abstractOut Y ≠ o ∧
        S.control.deltaStar q (plannedAbstract α₁) = some q₁ ∧
        M.Exec (φ q, r) (plannedInputs α₁) β₁ (φ q₁, r₁) ∧
        M.Step (φ q₁, r₁) (X, Y) (s₂, r₂) ∧
        ∃ sOld, M.HasAbstractStep (φ q₁) (abstractIn X) o sOld) := by
  induction α generalizing q r β with
  | nil =>
    cases β with
    | nil =>
      simp only [plannedAbstract_nil, ControlNFSM.deltaStar_nil, Option.some.injEq] at hplan
      rw [plannedInputs_nil, EFSM.exec_nil_iff] at hexec
      rcases Prod.mk.inj hexec with ⟨hs, _⟩
      exact Or.inl ⟨by simp, hs.symm.trans (congrArg φ hplan)⟩
    | cons _ _ => exact absurd hexec.length_eq (by simp)
  | cons p αrest ih =>
    rcases p with ⟨X, o⟩
    cases β with
    | nil => exact absurd hexec.length_eq (by simp)
    | cons Y βrest =>
      rw [plannedAbstract_cons, ControlNFSM.deltaStar_cons] at hplan
      cases hd : S.control.delta q (abstractIn X) o with
      | none => simp [hd] at hplan
      | some q₁ =>
        simp only [hd, Option.bind_some] at hplan
        rw [plannedInputs_cons, EFSM.exec_cons_iff] at hexec
        rcases hexec with ⟨⟨s₁, r₁⟩, hstep, hrem⟩
        by_cases hmatch : abstractOut Y = o
        · have hMstep : M.controlNFSM.delta (φ q) (abstractIn X) o = some s₁ := by
            rw [← hmatch]
            exact hobs.controlNFSM_step hstep
          have hMplan : M.controlNFSM.delta (φ q) (abstractIn X) o = some (φ q₁) :=
            SampledFSM.transitionSound_iff.mp htr q (abstractIn X) o q₁ hd
          have hs₁ : s₁ = φ q₁ := Option.some.inj (hMstep.symm.trans hMplan)
          subst hs₁
          rcases ih hplan hrem with ⟨hout, hfin⟩ |
            ⟨α₁, α₂, X', o', β₁, β₂, Y', qmid, rmid, r₂, s₂,
              hα, hβ, hpref, hne, hds, hex₁, hst, hold⟩
          · exact Or.inl ⟨by simp [hmatch, hout], hfin⟩
          · refine Or.inr ⟨(X, o) :: α₁, α₂, X', o', Y :: β₁, β₂, Y', qmid, rmid, r₂, s₂,
              by simp [hα], by simp [hβ], by simp [hmatch, hpref], hne, ?_, ?_, hst, hold⟩
            · rw [plannedAbstract_cons, ControlNFSM.deltaStar_cons, hd, Option.bind_some]
              exact hds
            · exact EFSM.exec_cons_iff.mpr ⟨(φ q₁, r₁), hstep, hex₁⟩
        · have hMplan : M.controlNFSM.delta (φ q) (abstractIn X) o = some (φ q₁) :=
            SampledFSM.transitionSound_iff.mp htr q (abstractIn X) o q₁ hd
          have hold : M.HasAbstractStep (φ q) (abstractIn X) o (φ q₁) :=
            (hobs.controlNFSM_delta_eq_some_iff (φ q) (φ q₁) (abstractIn X) o).mp hMplan
          exact Or.inr ⟨[], αrest, X, o, [], βrest, Y, q, r, r₁, s₁,
            rfl, rfl, by simp, hmatch, by simp, EFSM.Exec.nil M (φ q, r), hstep, ⟨φ q₁, hold⟩⟩

/-- If a deterministic EFSM produces two different abstract outputs from the same control state
and the exact same concrete input `X`, then the two register configurations must differ — and if
guards respect `Rg`, they must already differ on `Rg` (`main.tex:532, 864`). -/
theorem guard_depends_on_registers_of_same_concrete_input
    {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO} {Rg : Set Idx}
    (hdet : M.Deterministic) (hgrd : M.GuardsRespect Rg)
    {s s₁' s₂' : Q} {r₁ r₂ r₁' r₂' : RegConfig Idx Dom}
    {X : ConcreteIn I PI} {Y₁ Y₂ : ConcreteOut O PO}
    (h₁ : M.Step (s, r₁) (X, Y₁) (s₁', r₁'))
    (h₂ : M.Step (s, r₂) (X, Y₂) (s₂', r₂'))
    (hne : abstractOut Y₁ ≠ abstractOut Y₂) :
    r₁.restrict Rg ≠ r₂.restrict Rg := by
  intro hreq
  exact hne (step_same_transition_of_guardsRespect hdet hgrd hreq h₁ h₂).1

end TransferGuardDiscovery

end Papers.arxiv_2406_07040

end
