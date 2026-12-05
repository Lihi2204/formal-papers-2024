module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07049.Reduction

/-!
# Examples, Counterexample Witnesses, and Non-Vacuity for Eiger-PORT+

Formalizes Example 1 (Section 3.2, `main.tex:598–618`), proves the strict-inequality counterexample
for the prose timestamp chain in Section 4.4 (`main.tex:912`), and provides concrete non-degenerate
reachable execution witnesses on `Fin 2` keys and `Fin 2` clients—including an inverted-commit
execution separating `eppTr` from `eppOrderedTr` while confirming Lemma 1 (`epp_reduction`) and
Theorem 1 (`epp_correct`).

## Main results

* `example1_eigerPort_diverges`: In Example 1, Eiger-PORT causes Alice to read `Y₃` before `Y₁`
  and Bob to read `Y₁` before `Y₃`, violating convergence (no strict order agrees with both).
* `example1_epp_converges`: In Example 1, Eiger-PORT+'s read-selection rule causes Bob to read
  `Y₁` then `Y₃` and Alice to read `Y₃` then `Y₄`, agreeing with the commit-timestamp total order
  `Y₁ < Y₃ < Y₄`.
* `epp_strict_ts_chain_false`: Disproof of the strict `<` timestamp chain stated in prose at
  `main.tex:912` (`gst < lst_map < lst < svr_clock`); the sharp invariant is `≤` (`epp_ts_chain`).
* `epp_strict_ts_chain_nontrivial_counterexample`: Non-initial reachable state witness with
  positive server clocks where all three equalities `gst = lstMap k = lst = svrClock` hold.
* `epp_inverted_commit_witness`: Concrete 6-step execution of `epp` on `Fin 2` keys and `Fin 2`
  clients whose final step violates `eppOrderedTr` (committing timestamp 1 after timestamp 2), yet
  whose final state lies in `(eppOrdered initVal).reach` and maps into `(absTCCv initVal).reach`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

section Example1

/-- The two clients of Example 1 (Section 3.2): Alice (`0`) and Bob (`1`). -/
abbrev ExClient : Type := Fin 2

/-- Alice in Example 1. -/
def alice : ExClient := 0

/-- Bob in Example 1. -/
def bob : ExClient := 1

/-- Version metadata for key `Y` in Example 1 (`main.tex:598–618`):
`Y₁` (Bob, cts 1), `Y₃` (Alice, cts 3), `Y₄` (Alice, cts 4). -/
structure ExVersion where
  /-- Transaction ID of the writer. -/
  txid : TxID ExClient
  /-- Commit timestamp of the version. -/
  cts : ℕ
  /-- Whether the write had concurrent write conflicts (used by Eiger-PORT's scan rule). -/
  hasConflict : Bool
  deriving DecidableEq

/-- Version `Y₁`: written by Bob with commit timestamp 1. -/
def verY1 : ExVersion := ⟨.tn 0 bob, 1, false⟩

/-- Version `Y₃`: written by Alice with commit timestamp 3. -/
def verY3 : ExVersion := ⟨.tn 0 alice, 3, true⟩

/-- Version `Y₄`: written by Alice with commit timestamp 4 (conflicting write). -/
def verY4 : ExVersion := ⟨.tn 1 alice, 4, true⟩

/-- Visibility condition of Eiger-PORT+ (`registerRead`, Figure 4): a committed version is eligible
for client `cl` at `gst` iff `cts ≤ gst` or it was written by `cl`. -/
def eppEligible (cl : ExClient) (gst : ℕ) (ver : ExVersion) : Prop :=
  ver.cts ≤ gst ∨ isWriter cl ver.txid

/-- Eiger-PORT's read-selection condition for a conflicting latest version (`main.tex:612–613`):
when `gst > 0` and the latest committed version below `gst` is an own write with write conflicts
(and no newer own write above `gst` exists), Eiger-PORT scans for the latest version below `gst`
written by a *different* client. -/
def eigerPortEligibleOnConflict (cl : ExClient) (gst : ℕ) (ver : ExVersion) : Prop :=
  ver.cts ≤ gst ∧ ¬ isWriter cl ver.txid

/-- **Example 1 — Eiger-PORT divergence (`main.tex:615–617`)**:
In Eiger-PORT, Alice observes `Y₃` at `gst = 0` (by RYW) and `Y₁` at `gst = 4` (by scanning past
her conflicting write `Y₄` to Bob's latest version `Y₁`), whereas Bob observes `Y₁` at `gst = 0`
(by RYW) and `Y₃` at `gst = 3`. Consequently, no asymmetric order `<` on versions can agree with
both Alice's order (`Y₃ < Y₁`) and Bob's order (`Y₁ < Y₃`). -/
theorem example1_eigerPort_diverges :
    (eppEligible alice 0 verY3 ∧ ¬ eppEligible alice 0 verY1) ∧
    (eppEligible bob 0 verY1 ∧ ¬ eppEligible bob 0 verY3) ∧
    (eigerPortEligibleOnConflict alice 4 verY1 ∧ ¬ eigerPortEligibleOnConflict alice 4 verY3 ∧
      ¬ eigerPortEligibleOnConflict alice 4 verY4) ∧
    (∀ R : ExVersion → ExVersion → Prop,
      (∀ x y, R x y → ¬ R y x) → ¬ (R verY3 verY1 ∧ R verY1 verY3)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Or.inr (by simp [verY3, isWriter_tn])
  · rintro (hle | hwr)
    · simp [verY1] at hle
    · simp [verY1, isWriter_tn, alice, bob] at hwr
  · exact Or.inr (by simp [verY1, isWriter_tn])
  · rintro (hle | hwr)
    · simp [verY3] at hle
    · simp [verY3, isWriter_tn, alice, bob] at hwr
  · exact ⟨by simp [verY1], by simp [verY1, isWriter_tn, alice, bob]⟩
  · rintro ⟨_, hnot⟩; exact hnot (by simp [verY3, isWriter_tn])
  · rintro ⟨_, hnot⟩; exact hnot (by simp [verY4, isWriter_tn])
  · rintro R hasym ⟨h31, h13⟩
    exact hasym verY3 verY1 h31 h13

/-- **Example 1 — Eiger-PORT+ convergence (`main.tex:617–618`)**:
Under Eiger-PORT+'s read-selection rule (`registerRead`), maximizing `txUniqueTS` over all
`eppEligible` versions selects:
* at `gst = 0`: `Y₃` for Alice and `Y₁` for Bob (RYW);
* at `gst = 3`: `Y₃` for Bob (among `{Y₁, Y₃}`);
* at `gst = 4`: `Y₄` for Alice (among `{Y₁, Y₃, Y₄}`).
Both clients' consecutive reads (`Y₁ < Y₃` for Bob and `Y₃ < Y₄` for Alice) agree with the strict
commit-timestamp total order `Y₁ < Y₃ < Y₄`. -/
theorem example1_epp_converges :
    txUniqueTS verY1.txid verY1.cts < txUniqueTS verY3.txid verY3.cts ∧
    txUniqueTS verY3.txid verY3.cts < txUniqueTS verY4.txid verY4.cts ∧
    (∀ v ∈ [verY1, verY3], eppEligible bob 3 v →
      txUniqueTS v.txid v.cts ≤ txUniqueTS verY3.txid verY3.cts) ∧
    (∀ v ∈ [verY1, verY3, verY4], eppEligible alice 4 v →
      txUniqueTS v.txid v.cts ≤ txUniqueTS verY4.txid verY4.cts) := by
  have h13 : txUniqueTS verY1.txid verY1.cts < txUniqueTS verY3.txid verY3.cts := by
    simp only [verY1, verY3, txUniqueTS_tn, WithBot.coe_lt_coe, Prod.Lex.lt_iff]
    exact Or.inl (by decide)
  have h34 : txUniqueTS verY3.txid verY3.cts < txUniqueTS verY4.txid verY4.cts := by
    simp only [verY3, verY4, txUniqueTS_tn, WithBot.coe_lt_coe, Prod.Lex.lt_iff]
    exact Or.inl (by decide)
  refine ⟨h13, h34, ?_, ?_⟩
  · intro v hv _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h13.le
    · exact le_refl _
  · intro v hv _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact (lt_trans h13 h34).le
    · exact h34.le
    · exact le_refl _

end Example1

section StrictTimestampDisproof

universe uK uV uC

/-- **Disproof of the strict timestamp chain at `main.tex:912` (`subsubsec:invariants-ep+`)**:
Section 4.4 of `arXiv:2411.07049` writes in prose that every reachable state `s` satisfies
`gst s cl < lst_map s cl k < lst s k < svr_clock s k`. This strict chain is false on every
nonempty system—even at the initial state `eppInitConfig`, all four quantities equal `0`.
The sharp invariant proved in `Invariants.lean` (`epp_ts_chain`) uses non-strict inequalities
`gst ≤ lst_map ≤ lst ≤ svr_clock`. -/
theorem epp_strict_ts_chain_false {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
    [Fintype Key] [Nonempty Key] [LinearOrder ClientID] [Nonempty ClientID]
    (initVal : Key → Val) :
    ¬ (∀ s ∈ (epp (ClientID := ClientID) initVal).reach, ∀ cl k,
        (s.cls cl).gst < (s.cls cl).lstMap k ∧
        (s.cls cl).lstMap k < (s.svrs k).lst ∧
        (s.svrs k).lst < (s.svrs k).svrClock) := by
  intro hall
  obtain ⟨k⟩ := ‹Nonempty Key›
  obtain ⟨cl⟩ := ‹Nonempty ClientID›
  have hinit : eppInitConfig (ClientID := ClientID) initVal ∈ (epp initVal).reach :=
    TransitionSystem.init_subset_reach _
      ((epp_init (ClientID := ClientID) initVal).symm ▸ Set.mem_singleton _)
  have hlt := (hall _ hinit cl k).1
  simp only [eppInitConfig_cls] at hlt
  exact Nat.lt_irrefl 0 hlt

end StrictTimestampDisproof

section ConcreteWitnesses

/-- Single-key write map assigning `v` to key `0` and `none` to key `1`. -/
private def writeKey0 (v : ℕ) : Fin 2 → Option ℕ := fun k => if k = 0 then some v else none

private theorem isFnUpdate_functionUpdate {α β : Type*} [DecidableEq α] (f : α → β) (a : α)
    (b : β) : IsFnUpdate f (Function.update f a b) a b :=
  ⟨Function.update_self _ _ _, fun _ hx => Function.update_of_ne hx _ _⟩

/-- **Non-trivial reachable counterexample to strict `<` at `main.tex:912`**:
There exists a non-initial reachable state `s ∈ (epp (fun _ => 0)).reach` on `Fin 2` keys and
`Fin 2` clients (after a completed write transaction on key `0`) where server `0` has strictly
positive clock `svrClock = 3`, `EPPInv (fun _ => 0) s` holds, and `lst = svrClock = 3` (so the
strict inequality `lst < svrClock` fails even on non-initial states with positive clocks, and
`gst = lstMap 1 = 0` so `gst < lstMap` also fails). -/
theorem epp_strict_ts_chain_nontrivial_counterexample :
    ∃ s ∈ (epp (ClientID := Fin 2) (fun _ : Fin 2 => (0 : ℕ))).reach,
      s ≠ eppInitConfig (fun _ : Fin 2 => (0 : ℕ)) ∧
      (s.svrs 0).svrClock = 3 ∧
      (s.svrs 0).lst = (s.svrs 0).svrClock ∧
      (s.cls 0).gst = (s.cls 0).lstMap 1 ∧
      (s.cls 0).lstMap 0 = (s.svrs 0).lst := by
  let zeroInit : Fin 2 → ℕ := fun _ => 0
  let s₀ : GlobalConf (Fin 2) ℕ (Fin 2) := eppInitConfig zeroInit
  have hr₀ : s₀ ∈ (epp zeroInit).reach :=
    TransitionSystem.init_subset_reach _
      ((epp_init (ClientID := Fin 2) zeroInit).symm ▸ Set.mem_singleton _)
  -- Step 1: clWriteInvoke 0 (writeKey0 42)
  let s₁ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₀ with
      cls := Function.update s₀.cls 0 { s₀.cls 0 with clState := .wtxnPrep (writeKey0 42) } }
  have ht₁ : eppTr s₀ (.clWriteInvoke 0 (writeKey0 42)) s₁ := by
    rw [eppTr_clWriteInvoke_iff]
    exact ⟨by simp [s₀], ⟨0, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hr₁ : s₁ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₀ ((epp_tr zeroInit _ _ _).mpr ht₁)
  -- Step 2: prepareWrite 0 0 0 42 (svrClock 0 -> 1, prepTs = 1)
  let svr₂ : ServerConf ℕ (Fin 2) :=
    { s₁.svrs 0 with
      svrState := Function.update (s₁.svrs 0).svrState (.tn 0 0) (.prep 0 1 42)
      svrClock := 1 }
  let s₂ : GlobalConf (Fin 2) ℕ (Fin 2) := { s₁ with svrs := Function.update s₁.svrs 0 svr₂ }
  have ht₂ : eppTr s₁ (.prepareWrite 0 0 0 42) s₂ := by
    rw [eppTr_prepareWrite_iff]
    refine ⟨writeKey0 42, by simp [s₁], rfl, by simp [s₁, s₀], by simp [s₁, s₀], rfl, ?_,
      rfl, rfl, rfl⟩
    have hsc : (s₁.svrs 0).svrClock = 0 := by simp [s₁, s₀]
    have hcc : (s₁.cls 0).clClock = 0 := by simp [s₁, s₀]
    rw [hsc, hcc]
    exact isFnUpdate_functionUpdate s₁.svrs 0 svr₂
  have hr₂ : s₂ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₁ ((epp_tr zeroInit _ _ _).mpr ht₂)
  -- Step 3: clWriteCommit 0 (writeKey0 42) 1 0 (viewsOf s₂ 0) 2 (clClock -> 2)
  let s₃ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₂ with
      cls := Function.update s₂.cls 0
        { s₂.cls 0 with clState := .wtxnCommit 1 (writeKey0 42), clClock := 2 }
      wtxnCts := Function.update s₂.wtxnCts (.tn 0 0) (some 1)
      ctsOrder := extendCtsOrder s₂ (.tn 0 0) 1 (writeKey0 42) }
  have ht₃ : eppTr s₂ (.clWriteCommit 0 (writeKey0 42) 1 0 (viewsOf s₂ 0) 2) s₃ := by
    rw [eppTr_clWriteCommit_iff, isClWriteCommit_iff]
    refine ⟨by simp [s₂, s₁], ⟨0, rfl⟩, ?_, ⟨0, rfl, ?_⟩, ?_, by simp [s₂, s₁, s₀], rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
    · intro k hk
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0
      simp [s₂, svr₂]
    · simp [s₂, svr₂]
    · intro k p hk hpt
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0
      simp [s₂, svr₂] at hpt
      omega
  have hr₃ : s₃ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₂ ((epp_tr zeroInit _ _ _).mpr ht₃)
  -- Step 4: commitWrite 0 0 0 (svrClock' = max 1 2 + 1 = 3, lst' = 3)
  let svr₄ : ServerConf ℕ (Fin 2) :=
    { svrState := Function.update (s₃.svrs 0).svrState (.tn 0 0) (.commit 1 3 3 42 (fun _ => none))
      svrClock := 3
      lst := 3 }
  let s₄ : GlobalConf (Fin 2) ℕ (Fin 2) := { s₃ with svrs := Function.update s₃.svrs 0 svr₄ }
  have ht₄ : eppTr s₃ (.commitWrite 0 0 0) s₄ := by
    rw [eppTr_commitWrite_iff]
    refine ⟨1, writeKey0 42, 0, 1, 42, 3, by simp [s₃], rfl, by simp [s₃, s₂, s₁, s₀],
      by simp [s₃, s₂, svr₂], ?_, rfl, ?_, rfl, rfl, rfl⟩
    · rw [isNextLst_iff]
      have hno_other_prep : ∀ (t' : TxID (Fin 2)) pend prep v, t' ≠ .tn 0 0 →
          (s₃.svrs 0).svrState t' ≠ .prep pend prep v := by
        intro t' pend prep v hne hst
        simp only [s₃, s₂, svr₂, Function.update_self, Function.update_of_ne hne, s₁, s₀,
          eppInitConfig_svrs] at hst
        split_ifs at hst
      refine ⟨fun t' pend prep v hne hst => absurd hst (hno_other_prep t' pend prep v hne),
        Or.inr ⟨hno_other_prep, by simp [s₃, s₂, svr₂]⟩⟩
    · have hclk : max (s₃.svrs 0).svrClock (s₃.cls 0).clClock + 1 = 3 := by simp [s₃, s₂, svr₂]
      rw [hclk]
      exact isFnUpdate_functionUpdate s₃.svrs 0 svr₄
  have hr₄ : s₄ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₃ ((epp_tr zeroInit _ _ _).mpr ht₄)
  -- Step 5: clWriteDone 0 0 (lstMap 0 := 3, lstMap 1 := 0)
  let lstMap₅ : Fin 2 → ℕ := fun k =>
    match writeKey0 42 k, (s₄.svrs k).svrState (.tn 0 0) with
    | some _, .commit _ lc _ _ _ => lc
    | _, _ => (s₄.cls 0).lstMap k
  let maxClk₅ : ℕ := Finset.univ.sup fun k =>
    match writeKey0 42 k, (s₄.svrs k).svrState (.tn 0 0) with
    | some _, .commit _ _ cc _ _ => cc
    | _, _ => 0
  let s₅ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₄ with
      cls := Function.update s₄.cls 0
        { s₄.cls 0 with
          clState := .idle
          clSn := 1
          clClock := max (s₄.cls 0).clClock maxClk₅ + 1
          lstMap := lstMap₅ } }
  have ht₅ : eppTr s₄ (.clWriteDone 0 0) s₅ := by
    rw [eppTr_clWriteDone_iff]
    refine ⟨1, writeKey0 42, by simp [s₄, s₃], by simp [s₄, s₃, s₂, s₁, s₀], ?_, ?_, rfl, rfl,
      rfl, rfl⟩
    · intro k hk
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0
      simp [s₄, svr₄]
    · dsimp only [s₅, lstMap₅, maxClk₅]
      congr 1
      congr 1
      · congr 2; congr 1; funext k
        cases writeKey0 42 k <;> cases (s₄.svrs k).svrState (.tn 0 0) <;> rfl
      · funext k
        cases writeKey0 42 k <;> cases (s₄.svrs k).svrState (.tn 0 0) <;> rfl
  have hr₅ : s₅ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₄ ((epp_tr zeroInit _ _ _).mpr ht₅)
  -- Check: at s₅, svrClock 0 = 3 = lst 0 = lstMap 0, and gst 0 = 0 = lstMap 1!
  refine ⟨s₅, hr₅, ?_, by simp [s₅, s₄, svr₄], by simp [s₅, s₄, svr₄], ?_, ?_⟩
  · intro heq
    have hclk := congrArg (fun s => (s.svrs 0).svrClock) heq
    simp [s₅, s₄, svr₄] at hclk
  · simp [s₅, s₄, s₃, s₂, s₁, s₀, lstMap₅, writeKey0]
  · simp [s₅, s₄, svr₄, lstMap₅, writeKey0]

/-- **Concrete inverted-commit execution witness & joint non-vacuity**:
On `Fin 2` keys and `Fin 2` clients, constructs an explicit 6-step `epp` execution where client `1`
prepares on key `0` with `prepTs = 1`, client `0` prepares on key `0` with `prepTs = 2`, client `0`
commits *first* (`cts = 2`), and client `1` commits *second* (`cts = 1`). The 6th step:
1. is a valid `eppTr` transition (`epp` reaches `s₆`),
2. **violates `eppOrderedTr`** (proving `eppOrderedTr` is strictly stronger than `eppTr`),
3. reaches a final state `s₆` that nonetheless belongs to `(eppOrdered (fun _ => 0)).reach` (by
   Lemma 1, `epp_reduction`), has `s₆.ctsOrder 0 = [.t0, .tn 0 1, .tn 0 0]`, and maps via
   `refMapEPP` into `(absTCCv (fun _ => 0)).reach` (by Theorem 1, `epp_correct`). -/
theorem epp_inverted_commit_witness :
    ∃ s₅ s₆ : GlobalConf (Fin 2) ℕ (Fin 2), ∃ e₆ : EPPEvent (Fin 2) ℕ (Fin 2),
      s₅ ∈ (epp (fun _ : Fin 2 => (0 : ℕ))).reach ∧
      eppTr s₅ e₆ s₆ ∧
      ¬ eppOrderedTr s₅ e₆ s₆ ∧
      s₆ ∈ (eppOrdered (fun _ : Fin 2 => (0 : ℕ))).reach ∧
      refMapEPP (fun _ : Fin 2 => (0 : ℕ)) s₆ ∈ (absTCCv (fun _ : Fin 2 => (0 : ℕ))).reach ∧
      s₆.ctsOrder 0 = [.t0, .tn 0 1, .tn 0 0] := by
  let zeroInit : Fin 2 → ℕ := fun _ => 0
  let s₀ : GlobalConf (Fin 2) ℕ (Fin 2) := eppInitConfig zeroInit
  have hr₀ : s₀ ∈ (epp zeroInit).reach :=
    TransitionSystem.init_subset_reach _
      ((epp_init (ClientID := Fin 2) zeroInit).symm ▸ Set.mem_singleton _)
  -- Step 1: clWriteInvoke 0 (writeKey0 20)
  let s₁ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₀ with
      cls := Function.update s₀.cls 0 { s₀.cls 0 with clState := .wtxnPrep (writeKey0 20) } }
  have ht₁ : eppTr s₀ (.clWriteInvoke 0 (writeKey0 20)) s₁ := by
    rw [eppTr_clWriteInvoke_iff]
    exact ⟨by simp [s₀], ⟨0, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hr₁ : s₁ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₀ ((epp_tr zeroInit _ _ _).mpr ht₁)
  -- Step 2: clWriteInvoke 1 (writeKey0 10)
  let s₂ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₁ with
      cls := Function.update s₁.cls 1 { s₁.cls 1 with clState := .wtxnPrep (writeKey0 10) } }
  have ht₂ : eppTr s₁ (.clWriteInvoke 1 (writeKey0 10)) s₂ := by
    rw [eppTr_clWriteInvoke_iff]
    exact ⟨by simp [s₁, s₀], ⟨0, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hr₂ : s₂ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₁ ((epp_tr zeroInit _ _ _).mpr ht₂)
  -- Step 3: prepareWrite 1 0 0 10 (svrClock 0 -> 1, prepTs = 1)
  let svr₃ : ServerConf ℕ (Fin 2) :=
    { s₂.svrs 0 with
      svrState := Function.update (s₂.svrs 0).svrState (.tn 0 1) (.prep 0 1 10)
      svrClock := 1 }
  let s₃ : GlobalConf (Fin 2) ℕ (Fin 2) := { s₂ with svrs := Function.update s₂.svrs 0 svr₃ }
  have ht₃ : eppTr s₂ (.prepareWrite 1 0 0 10) s₃ := by
    rw [eppTr_prepareWrite_iff]
    refine ⟨writeKey0 10, by simp [s₂], rfl, by simp [s₂, s₁, s₀], by simp [s₂, s₁, s₀], rfl,
      ?_, rfl, rfl, rfl⟩
    have hsc : (s₂.svrs 0).svrClock = 0 := by simp [s₂, s₁, s₀]
    have hcc : (s₂.cls 1).clClock = 0 := by simp [s₂, s₁, s₀]
    rw [hsc, hcc]
    exact isFnUpdate_functionUpdate s₂.svrs 0 svr₃
  have hr₃ : s₃ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₂ ((epp_tr zeroInit _ _ _).mpr ht₃)
  -- Step 4: prepareWrite 0 0 0 20 (svrClock 1 -> 2, prepTs = 2)
  let svr₄ : ServerConf ℕ (Fin 2) :=
    { s₃.svrs 0 with
      svrState := Function.update (s₃.svrs 0).svrState (.tn 0 0) (.prep 1 2 20)
      svrClock := 2 }
  let s₄ : GlobalConf (Fin 2) ℕ (Fin 2) := { s₃ with svrs := Function.update s₃.svrs 0 svr₄ }
  have ht₄ : eppTr s₃ (.prepareWrite 0 0 0 20) s₄ := by
    rw [eppTr_prepareWrite_iff]
    refine ⟨writeKey0 20, by simp [s₃, s₂, s₁], rfl, by simp [s₃, s₂, s₁, s₀], ?_, rfl,
      ?_, rfl, rfl, rfl⟩
    · simp [s₃, svr₃, s₂, s₁, s₀]
    · have hclk : max (s₃.svrs 0).svrClock (s₃.cls 0).clClock + 1 = 2 := by
        simp [s₃, svr₃, s₂, s₁, s₀]
      rw [hclk]
      exact isFnUpdate_functionUpdate s₃.svrs 0 svr₄
  have hr₄ : s₄ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₃ ((epp_tr zeroInit _ _ _).mpr ht₄)
  -- Step 5: clWriteCommit 0 (cts = 2) FIRST
  let s₅ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₄ with
      cls := Function.update s₄.cls 0
        { s₄.cls 0 with clState := .wtxnCommit 2 (writeKey0 20), clClock := 3 }
      wtxnCts := Function.update s₄.wtxnCts (.tn 0 0) (some 2)
      ctsOrder := extendCtsOrder s₄ (.tn 0 0) 2 (writeKey0 20) }
  have ht₅ : eppTr s₄ (.clWriteCommit 0 (writeKey0 20) 2 0 (viewsOf s₄ 0) 3) s₅ := by
    rw [eppTr_clWriteCommit_iff, isClWriteCommit_iff]
    refine ⟨by simp [s₄, s₃, s₂, s₁], ⟨0, rfl⟩, ?_, ⟨0, rfl, ?_⟩, ?_, by simp [s₄, s₃, s₂, s₁, s₀],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro k hk
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0; simp [s₄, svr₄]
    · simp [s₄, svr₄]
    · intro k p hk hpt
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0; simp [s₄, svr₄] at hpt; omega
  have hr₅ : s₅ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₄ ((epp_tr zeroInit _ _ _).mpr ht₅)
  -- Step 6: clWriteCommit 1 (cts = 1) SECOND (out-of-order!)
  let e₆ : EPPEvent (Fin 2) ℕ (Fin 2) := .clWriteCommit 1 (writeKey0 10) 1 0 (viewsOf s₅ 1) 2
  let s₆ : GlobalConf (Fin 2) ℕ (Fin 2) :=
    { s₅ with
      cls := Function.update s₅.cls 1
        { s₅.cls 1 with clState := .wtxnCommit 1 (writeKey0 10), clClock := 2 }
      wtxnCts := Function.update s₅.wtxnCts (.tn 0 1) (some 1)
      ctsOrder := extendCtsOrder s₅ (.tn 0 1) 1 (writeKey0 10) }
  have ht₆ : eppTr s₅ e₆ s₆ := by
    rw [eppTr_clWriteCommit_iff, isClWriteCommit_iff]
    refine ⟨by simp [s₅, s₄, s₃, s₂], ⟨0, rfl⟩, ?_, ⟨0, rfl, ?_⟩, ?_,
      by simp [s₅, s₄, s₃, s₂, s₁, s₀], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro k hk
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0; simp [s₅, s₄, svr₄, s₃, svr₃]
    · simp [s₅, s₄, svr₄, s₃, svr₃]
    · intro k p hk hpt
      have hk0 : k = 0 := by by_contra hne; simp [writeKey0, hne] at hk
      subst hk0; simp [s₅, s₄, svr₄, s₃, svr₃] at hpt; omega
  have hr₆ : s₆ ∈ (epp zeroInit).reach :=
    TransitionSystem.reach_step hr₅ ((epp_tr zeroInit _ _ _).mpr ht₆)
  -- Compute s₅.ctsOrder 0 = [.t0, .tn 0 0]
  have hord₅ : s₅.ctsOrder 0 = [.t0, .tn 0 0] := by
    have hprev : s₄.ctsOrder 0 = [.t0] := by simp [s₄, s₃, s₂, s₁, s₀]
    change extendCtsOrder s₄ (.tn 0 0) 2 (writeKey0 20) 0 = [.t0, .tn 0 0]
    rw [extendCtsOrder_apply, hprev]
    simp only [writeKey0, ↓reduceIte, Option.isSome_some]
    rw [insertByUT_eq_append_of_gt]
    · rfl
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [uniqueTSOf_t0, uniqueTSOf_tn_of_some (Function.update_self _ _ _), txUniqueTS_tn]
      exact WithBot.bot_lt_coe _
  -- Show Step 6 violates eppOrderedTr
  have hnot_ord : ¬ eppOrderedTr s₅ e₆ s₆ := by
    intro hord
    have hic : IsOrderedCommit s₅ 1 0 1 := ((eppOrderedTr_iff).mp hord).2
    have hlt := (isOrderedCommit_iff).mp hic 0 (.tn 0 0) (by rw [hord₅]; simp)
    have hw5 : s₅.wtxnCts (.tn 0 0) = some 2 := Function.update_self _ _ _
    rw [uniqueTSOf_tn_of_some hw5, txUniqueTS_lt_iff] at hlt
    rcases hlt with h21 | ⟨h21, _⟩ <;> omega
  -- Compute s₆.ctsOrder 0 = [.t0, .tn 0 1, .tn 0 0]
  have hord₆ : s₆.ctsOrder 0 = [.t0, .tn 0 1, .tn 0 0] := by
    change extendCtsOrder s₅ (.tn 0 1) 1 (writeKey0 10) 0 = [.t0, .tn 0 1, .tn 0 0]
    rw [extendCtsOrder_apply, hord₅]
    simp only [writeKey0, ↓reduceIte, Option.isSome_some]
    let w6 := Function.update s₅.wtxnCts (.tn 0 1) (some 1)
    have hne01 : (TxID.tn 0 (0 : Fin 2)) ≠ .tn 0 1 := by
      intro h; injection h with _ h'; exact absurd h' (by decide)
    have hw0 : w6 (.tn 0 0) = some 2 := by
      dsimp only [w6]
      rw [Function.update_of_ne hne01]
      exact Function.update_self _ _ _
    have h0_lt_1 : uniqueTSOf w6 .t0 < uniqueTSOf w6 (.tn 0 1) := by
      rw [uniqueTSOf_t0, uniqueTSOf_tn_of_some (Function.update_self _ _ _), txUniqueTS_tn]
      exact WithBot.bot_lt_coe _
    have h0_lt_0 : uniqueTSOf w6 .t0 < uniqueTSOf w6 (.tn 0 0) := by
      rw [uniqueTSOf_t0, uniqueTSOf_tn_of_some hw0, txUniqueTS_tn]
      exact WithBot.bot_lt_coe _
    have h1_lt_0 : uniqueTSOf w6 (.tn 0 1) < uniqueTSOf w6 (.tn 0 0) := by
      rw [uniqueTSOf_tn_of_some (Function.update_self _ _ _), uniqueTSOf_tn_of_some hw0,
        txUniqueTS_lt_iff]
      exact Or.inl (by omega)
    have hstep1 : ([.t0, .tn 0 0] : List (TxID (Fin 2))) = insertByUT w6 (.tn 0 0) [.t0] := by
      symm
      rw [insertByUT_eq_append_of_gt]
      · rfl
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact h0_lt_0
    have hstep2 : insertByUT w6 (.tn 0 1) [.t0] = [.t0, .tn 0 1] := by
      rw [insertByUT_eq_append_of_gt]
      · rfl
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact h0_lt_1
    have hstep3 : insertByUT w6 (.tn 0 0) [.t0, .tn 0 1] = [.t0, .tn 0 1, .tn 0 0] := by
      rw [insertByUT_eq_append_of_gt]
      · rfl
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h0_lt_0
        · exact h1_lt_0
    change insertByUT w6 (.tn 0 1) [.t0, .tn 0 0] = [.t0, .tn 0 1, .tn 0 0]
    rw [hstep1, insertByUT_comm (ne_of_lt h1_lt_0), hstep2, hstep3]
  refine ⟨s₅, s₆, e₆, hr₅, ht₆, hnot_ord, ?_, ?_, hord₆⟩
  · rw [← epp_reduction zeroInit]; exact hr₆
  · exact epp_correct zeroInit ⟨s₆, hr₆, rfl⟩

end ConcreteWitnesses

end Papers.arxiv_2411_07049

end
