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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2406_07040.Theory

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! # Algorithms 1–4: `Home`, `Backbone`, `Transfer`, `reduceFSM`, and `ehW`

Formalizes the four algorithms in the annex (`main.tex:1012-1322`) and the reduction/generalization
steps (`main.tex:920, 1302-1319`) of *Learning EFSM Models with Registers in Guards*
(`arXiv:2406.07040`):

- **Algorithm 1 (`Home`, `main.tex:1012-1044`)**: `HomingTable`, `homeIter`, `homeExec`,
  exact soundness (`homeIter_preserves_sound`), and finite termination bound
  (`home_terminates_and_sound`, `home_from_empty_terminates_in_bound`).
- **Algorithms 2 & 3 (`Backbone` & `Transfer`, `main.tex:1049-1230`)**: `BackboneState`,
  `BackboneInvariant`, invariant preservation across homing (`backboneHomeStep_preserves_inv`),
  `Ω`/`ω` self-loop (`backboneOmegaStep_preserves_inv`), known-transition sampling
  (`backboneSampleKnownStep_preserves_inv`), and partial-tail characterization
  (`backboneCompleteTailStep_preserves_inv`), plus a finite learning progress bound
  (`backbone_progress_bound`).
- **NFSM Reduction (`reduceFSM`, `main.tex:920, 1302-1304`)**: quotient reduction preserving
  `Cslib.LTS.Bisimilarity` and `Cslib.LTS.TraceEq` (`reduceFSM_bisimilar`), SUL-kernel reduction
  existence (`sulKernel_isCompatibleReduction`), and proof of non-uniqueness of minimal compatible
  reductions (`exists_nonunique_minimal_compatible_reduction`, `main.tex:1304`).
- **Algorithm 4 (`ehW` MAT Loop, `main.tex:1236-1322`)**: MAT equivalence oracle (`MATOracle`),
  termination soundness (`ehW_termination_sound`), and data counterexample refutation
  (`dataCounterexample_refutes_consistent_hypothesis`).
-/

public section

namespace Papers.arxiv_2406_07040

/-! ## Algorithm 1: `Home` (`main.tex:1012-1044`) -/

section AlgorithmHome

variable {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}

/-- Homing characterization table `H : O* → W → Option O*` recording learned abstract responses
to characterization words `w ∈ W` from each homing abstract output `η = π(a)`
(`main.tex:1026-1035`). -/
abbrev HomingTable (I : Type*) (PI : I → Type*) (O : Type*)
    (W : Set (List (ConcreteIn I PI))) : Type _ :=
  List O → W → Option (List O)

/-- The empty homing table `H = ∅` (`main.tex:1053`). -/
def HomingTable.empty {I : Type*} {PI : I → Type*} {O : Type*}
    {W : Set (List (ConcreteIn I PI))} : HomingTable I PI O W :=
  fun _ _ ↦ none

/-- Soundness of a homing table `H`: whenever `H η w = some ξ`, executing `w` from any
configuration `(sh, rh)` reached after homing `h` with abstract output `η` yields abstract
output `ξ`. -/
def HomingTable.Sound (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (h : List (ConcreteIn I PI))
    {W : Set (List (ConcreteIn I PI))} (H : HomingTable I PI O W) : Prop :=
  ∀ η w ξ, H η w = some ξ →
    ∀ s₀ r₀ a sh rh,
      M.Exec (s₀, r₀) h a (sh, rh) →
      abstractOutWord a = η →
      M.runAbsOut hcomp (sh, rh) w.1 = ξ

/-- Characterization of `HomingTable.Sound`. -/
theorem HomingTable.sound_iff {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    {hcomp : M.Complete} {h : List (ConcreteIn I PI)}
    {W : Set (List (ConcreteIn I PI))} {H : HomingTable I PI O W} :
    H.Sound M hcomp h ↔
      ∀ η w ξ, H η w = some ξ →
        ∀ s₀ r₀ a sh rh,
          M.Exec (s₀, r₀) h a (sh, rh) →
          abstractOutWord a = η →
          M.runAbsOut hcomp (sh, rh) w.1 = ξ :=
  Iff.rfl

/-- The empty homing table is vacuously sound. -/
theorem HomingTable.empty_sound (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (h : List (ConcreteIn I PI))
    (W : Set (List (ConcreteIn I PI))) :
    (HomingTable.empty (I := I) (PI := PI) (O := O) (W := W)).Sound M hcomp h := by
  intro η w ξ heq
  exact absurd heq (by simp [HomingTable.empty])

/-- All lists of length `len` over a finite abstract output alphabet `O`. -/
noncomputable def outputWordsOfLen (O : Type*) [Fintype O] (len : ℕ) : Finset (List O) :=
  @Finset.image (Fin len → O) (List O) (Classical.decEq _)
    (fun f : Fin len → O ↦ List.ofFn f) Finset.univ

/-- Every list of length `len` belongs to `outputWordsOfLen O len`. -/
theorem mem_outputWordsOfLen {O : Type*} [Fintype O] {l : List O} {len : ℕ}
    (hlen : l.length = len) : l ∈ outputWordsOfLen O len := by
  rw [outputWordsOfLen, @Finset.mem_image _ _ (Classical.decEq _)]
  refine ⟨fun i ↦ l[i.1]'(by omega), Finset.mem_univ _, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i h₁ h₂
    simp

/-- Cardinality of `outputWordsOfLen O len` is bounded by `|O|^len`. -/
theorem card_outputWordsOfLen_le (O : Type*) [Fintype O] (len : ℕ) :
    (outputWordsOfLen O len).card ≤ Fintype.card O ^ len := by
  rw [outputWordsOfLen]
  calc
    (@Finset.image (Fin len → O) (List O) (Classical.decEq _)
        (fun f : Fin len → O ↦ List.ofFn f) Finset.univ).card
        ≤ (Finset.univ : Finset (Fin len → O)).card :=
          @Finset.card_image_le (Fin len → O) (List O) Finset.univ
            (fun f : Fin len → O ↦ List.ofFn f) (Classical.decEq _)
    _ = Fintype.card O ^ len := by simp [Fintype.card_pi]

/-- Defined `(η, w)` entries of `H` over length-`len` abstract outputs and finite `W`. -/
noncomputable def HomingTable.definedEntries {W : Set (List (ConcreteIn I PI))}
    [Fintype O] [Fintype W]
    (len : ℕ) (H : HomingTable I PI O W) : Finset (List O × W) :=
  ((outputWordsOfLen O len) ×ˢ (Finset.univ : Finset W)).filter (fun p ↦ (H p.1 p.2).isSome)

/-- Upper bound on the number of defined entries in `H`. -/
theorem HomingTable.card_definedEntries_le {W : Set (List (ConcreteIn I PI))}
    [Fintype O] [Fintype W]
    (len : ℕ) (H : HomingTable I PI O W) :
    (H.definedEntries len).card ≤ (outputWordsOfLen O len).card * Fintype.card W := by
  rw [HomingTable.definedEntries]
  calc
    (((outputWordsOfLen O len) ×ˢ (Finset.univ : Finset W)).filter
        (fun p ↦ (H p.1 p.2).isSome)).card
        ≤ ((outputWordsOfLen O len) ×ˢ (Finset.univ : Finset W)).card :=
          Finset.card_filter_le _ _
    _ = (outputWordsOfLen O len).card * Fintype.card W := by
          simp [Finset.card_product]

/-- One iteration of Algorithm 1 (`Home`, `main.tex:1015-1038`):
Applies homing sequence `h` to observe abstract output `η = π(a)` and reach `(sh, rh)`.
If some `w ∈ W` has `H η w = none`, applies `w`, extends `H` with `w ↦ π(y)`, and returns
`Sum.inl (cfgNext, H')` to continue; otherwise returns `Sum.inr ((sh, rh), q, H)` with the
identified `CharState` `q = (H(η), ρ_w(rh))`. -/
noncomputable def homeIter (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (h : List (ConcreteIn I PI))
    (cfg : Q × RegConfig Idx Dom) (H : HomingTable I PI O W) :
    ((Q × RegConfig Idx Dom) × HomingTable I PI O W) ⊕
      ((Q × RegConfig Idx Dom) × CharState Idx Dom Rw I PI O W × HomingTable I PI O W) :=
  let _ := Classical.propDecidable
  let η := M.runAbsOut hcomp cfg h
  let cfgH := M.runCfg hcomp cfg h
  if hex : ∃ w : W, H η w = none then
    let w := hex.choose
    let ξ := M.runAbsOut hcomp cfgH w.1
    let cfgNext := M.runCfg hcomp cfgH w.1
    let H' : HomingTable I PI O W :=
      fun η' w' ↦ if η' = η ∧ w' = w then some ξ else H η' w'
    Sum.inl (cfgNext, H')
  else
    let q : CharState Idx Dom Rw I PI O W :=
      { char := fun w ↦ (H η w).get (by
          cases hopt : H η w with
          | none => exact absurd ⟨w, hopt⟩ hex
          | some _ => rfl)
        regW := cfgH.2.restrict Rw }
    Sum.inr (cfgH, q, H)

/-- **Soundness and Strict Progress of One `Home` Iteration
(Algorithm 1, `main.tex:1015-1038`)**:
Under `Rw ⊆ Rg`, register-homing `h`, and `Rw`-invariance of `W`:
- a non-terminating step preserves `H.Sound` and strictly increases
  `(H.definedEntries h.length).card` (when `O` and `W` are finite);
- a terminating step preserves `H.Sound` and returns the exact `CharState` of the reached SUL
  configuration `cfgH`. -/
theorem homeIter_preserves_sound {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw Rg : Set Idx} (hsub : Rw ⊆ Rg)
    {W : Set (List (ConcreteIn I PI))} {h : List (ConcreteIn I PI)}
    (hhom : IsRegisterHomingSeq M Rg h)
    (hinv : ∀ w ∈ W, M.WordInvariantOn Rw w)
    (cfg : Q × RegConfig Idx Dom) (H : HomingTable I PI O W)
    (hSound : H.Sound M hcomp h) :
    match homeIter M hcomp Rw W h cfg H with
    | Sum.inl (_, H') =>
        H'.Sound M hcomp h ∧
        ∀ [Fintype O] [Fintype W],
          (H.definedEntries h.length).card < (H'.definedEntries h.length).card
    | Sum.inr (cfgH, q, H') =>
        H'.Sound M hcomp h ∧ q = M.charStateOf hcomp Rw W cfgH.1 cfgH.2 := by
  classical
  simp only [homeIter]
  split_ifs with hex
  · refine ⟨?_, ?_⟩
    · intro η' w' ξ' hH' s₀ r₀ a sh rh hexec hη'
      by_cases heq : η' = M.runAbsOut hcomp cfg h ∧ w' = hex.choose
      · rcases heq with ⟨hηeq, hweq⟩
        subst hηeq hweq
        simp only [and_self, ↓reduceIte, Option.some.injEq] at hH'
        rw [← hH']
        have hh₁ := M.exec_runOut_runCfg hcomp cfg h
        have hη_eq : abstractOutWord (M.runOut hcomp cfg h) = abstractOutWord a := by
          rw [← M.runAbsOut_eq_abstractOutWord hcomp cfg h, hη']
        rcases (isRegisterHomingSeq_iff.mp hhom).2 cfg.1 cfg.2 s₀ r₀ _ a
            (M.runCfg hcomp cfg h).1 (M.runCfg hcomp cfg h).2 sh rh hh₁ hexec hη_eq with
          ⟨hsEq, hrgEq⟩
        have hrwEq : (M.runCfg hcomp cfg h).2.restrict Rw = rh.restrict Rw :=
          RegConfig.restrict_mono hsub hrgEq
        have hwa := EFSM.wordInvariantOn_iff.mp (hinv hex.choose.1 hex.choose.2)
          (M.runCfg hcomp cfg h).1 (M.runCfg hcomp cfg h).2 rh _ _ _ _ hrwEq
          (M.exec_runOut_runCfg hcomp ((M.runCfg hcomp cfg h).1, (M.runCfg hcomp cfg h).2)
            hex.choose.1)
          (M.exec_runOut_runCfg hcomp ((M.runCfg hcomp cfg h).1, rh) hex.choose.1)
        rw [EFSM.runAbsOut_eq_abstractOutWord]
        conv_rhs => rw [EFSM.runAbsOut_eq_abstractOutWord]
        rw [← hsEq]
        exact hwa.symm
      · simp only [heq, ↓reduceIte] at hH'
        exact hSound η' w' ξ' hH' s₀ r₀ a sh rh hexec hη'
    · intro _ _
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(M.runAbsOut hcomp cfg h, hex.choose), ?_, ?_⟩
        · simp only [HomingTable.definedEntries, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, and_true, ↓reduceIte, Option.isSome_some]
          exact mem_outputWordsOfLen (M.runAbsOut_length hcomp cfg h)
        · simp only [HomingTable.definedEntries, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, and_true, not_and]
          intro _
          simp [hex.choose_spec]
      · intro p hp
        simp only [HomingTable.definedEntries, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_cases heq : p.1 = M.runAbsOut hcomp cfg h ∧ p.2 = hex.choose
        · simp [heq]
        · simpa [heq] using hp.2
  · refine ⟨hSound, ?_⟩
    refine CharState.ext (funext fun w ↦ ?_) (by simp)
    have hsome : (H (M.runAbsOut hcomp cfg h) w).isSome = true := by
      cases hopt : H (M.runAbsOut hcomp cfg h) w with
      | none => exact absurd ⟨w, hopt⟩ hex
      | some _ => rfl
    have hget : H (M.runAbsOut hcomp cfg h) w =
        some ((H (M.runAbsOut hcomp cfg h) w).get hsome) := (Option.some_get hsome).symm
    have hval := hSound (M.runAbsOut hcomp cfg h) w ((H (M.runAbsOut hcomp cfg h) w).get hsome)
      hget cfg.1 cfg.2 (M.runOut hcomp cfg h) (M.runCfg hcomp cfg h).1 (M.runCfg hcomp cfg h).2
      (M.exec_runOut_runCfg hcomp cfg h) (M.runAbsOut_eq_abstractOutWord hcomp cfg h).symm
    simpa [EFSM.charStateOf_char] using hval.symm

/-- Fuel-bounded execution of Algorithm 1 (`Home`, `main.tex:1012-1044`). -/
noncomputable def homeExec (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (h : List (ConcreteIn I PI)) :
    ℕ → Q × RegConfig Idx Dom → HomingTable I PI O W →
      Option ((Q × RegConfig Idx Dom) × CharState Idx Dom Rw I PI O W × HomingTable I PI O W)
  | 0, _, _ => none
  | fuel + 1, cfg, H =>
    match homeIter M hcomp Rw W h cfg H with
    | Sum.inl (cfg', H') => homeExec M hcomp Rw W h fuel cfg' H'
    | Sum.inr res => some res

/-- **Algorithm 1 (`Home`) Termination & Soundness Theorem (`main.tex:1012-1044`)**:
For finite abstract output alphabet `O` and finite characterization set `W`, running `homeExec`
from any sound homing table `H` with fuel
`(outputWordsOfLen O h.length).card * |W| + 1 - (H.definedEntries h.length).card`
always terminates and returns a sound homing table `H'` together with the exact `CharState`
`q = M.charStateOf hcomp Rw W sh rh` of the reached SUL configuration `(sh, rh)`. -/
theorem home_terminates_and_sound [Fintype O]
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw Rg : Set Idx} (hsub : Rw ⊆ Rg)
    {W : Set (List (ConcreteIn I PI))} [Fintype W] {h : List (ConcreteIn I PI)}
    (hhom : IsRegisterHomingSeq M Rg h)
    (hinv : ∀ w ∈ W, M.WordInvariantOn Rw w)
    (fuel : ℕ) (cfg : Q × RegConfig Idx Dom) (H : HomingTable I PI O W)
    (hSound : H.Sound M hcomp h)
    (hfuel : (outputWordsOfLen O h.length).card * Fintype.card W + 1 ≤
      fuel + (H.definedEntries h.length).card) :
    ∃ cfgH q H',
      homeExec M hcomp Rw W h fuel cfg H = some (cfgH, q, H') ∧
      H'.Sound M hcomp h ∧
      q = M.charStateOf hcomp Rw W cfgH.1 cfgH.2 := by
  induction fuel generalizing cfg H with
  | zero =>
    have hle := H.card_definedEntries_le h.length
    omega
  | succ k ih =>
    have hstep := homeIter_preserves_sound hcomp hsub hhom hinv cfg H hSound
    simp only [homeExec]
    cases hres : homeIter M hcomp Rw W h cfg H with
    | inl p =>
      rcases p with ⟨cfg', H'⟩
      rw [hres] at hstep
      rcases hstep with ⟨hSound', hlt⟩
      have hlt' := @hlt _ _
      exact ih cfg' H' hSound' (by omega)
    | inr r =>
      rcases r with ⟨cfgH, q, H'⟩
      rw [hres] at hstep
      exact ⟨cfgH, q, H', rfl, hstep.1, hstep.2⟩

/-- Starting from `H = ∅`, Algorithm 1 (`Home`) terminates within `|O|^{|h|} * |W| + 1` iterations
and returns the exact `CharState` of the reached SUL configuration. -/
theorem home_from_empty_terminates_in_bound [Fintype O]
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw Rg : Set Idx} (hsub : Rw ⊆ Rg)
    {W : Set (List (ConcreteIn I PI))} [Fintype W] {h : List (ConcreteIn I PI)}
    (hhom : IsRegisterHomingSeq M Rg h)
    (hinv : ∀ w ∈ W, M.WordInvariantOn Rw w)
    (cfg : Q × RegConfig Idx Dom) :
    ∃ cfgH q H',
      homeExec M hcomp Rw W h (Fintype.card O ^ h.length * Fintype.card W + 1)
        cfg HomingTable.empty = some (cfgH, q, H') ∧
      H'.Sound M hcomp h ∧
      q = M.charStateOf hcomp Rw W cfgH.1 cfgH.2 := by
  classical
  have hle : (outputWordsOfLen O h.length).card * Fintype.card W ≤
      Fintype.card O ^ h.length * Fintype.card W :=
    Nat.mul_le_mul_right _ (card_outputWordsOfLen_le O h.length)
  exact home_terminates_and_sound hcomp hsub hhom hinv
    (Fintype.card O ^ h.length * Fintype.card W + 1) cfg HomingTable.empty
    (HomingTable.empty_sound M hcomp h W) (by omega)

end AlgorithmHome

/-! ## Algorithms 2 & 3: `Backbone` State, Invariants, and Progress (`main.tex:1049-1230`) -/

section AlgorithmBackbone

variable {Q Idx I O : Type*} {Dom : Idx → Type*} {PI : I → Type*} {PO : O → Type*}

/-- Partial characterization map `W → Option O*` representing a "state under construction"
(`main.tex:1077-1078, 1092-1102`). -/
abbrev PartialChar (I : Type*) (PI : I → Type*) (O : Type*)
    (W : Set (List (ConcreteIn I PI))) : Type _ :=
  W → Option (List O)

/-- Learner state maintained by Algorithm 2 (`Backbone`) and Algorithm 3 (`Transfer`)
(`main.tex:1052-1129`). -/
structure BackboneState (Idx : Type*) (Dom : Idx → Type*) (Rw : Set Idx)
    (I : Type*) (PI : I → Type*) (O : Type*) (PO : O → Type*)
    (W : Set (List (ConcreteIn I PI))) where
  /-- Homing characterization table `H`. -/
  homing : HomingTable I PI O W
  /-- Discovered complete states `Q ⊆ (W → O*) × R_w`. -/
  states : Set (CharState Idx Dom Rw I PI O W)
  /-- Partially learned sampled FSM `(Q_inf, Δ, Λ)`. -/
  sampled : SampledFSM (CharState Idx Dom Rw I PI O W) (RegConfig Idx Dom) I PI O PO
  /-- Partial tail characterizations for transitions whose tail is still under construction. -/
  partialTail : CharState Idx Dom Rw I PI O W → I → O → PartialChar I PI O W
  /-- Cached access sequences `A(η)(q, r) = α` from homing tail `η` to `(q, r)`. -/
  access : List O → CharState Idx Dom Rw I PI O W → RegConfig Idx Dom →
    Option (List (ConcreteIn I PI))
  /-- Current inferred state `q` (`none` represents `⊥`). -/
  curState : Option (CharState Idx Dom Rw I PI O W)
  /-- Current register configuration `r`. -/
  curReg : RegConfig Idx Dom

/-- Soundness invariant of `BackboneState` relative to an SUL `M` and state projection `φ`
(`main.tex:1049-1230`). -/
structure BackboneInvariant (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw Rg : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (h : List (ConcreteIn I PI))
    (φ : CharState Idx Dom Rw I PI O W → Q)
    (st : BackboneState Idx Dom Rw I PI O PO W)
    (sCur : Q) (rCur : RegConfig Idx Dom) : Prop where
  /-- Homing table `H` is sound. -/
  homingSound : st.homing.Sound M hcomp h
  /-- Every discovered state `q ∈ Q` matches `charStateOf (φ q)` for some register configuration. -/
  statesSound : ∀ q ∈ st.states, ∃ r, q = M.charStateOf hcomp Rw W (φ q) r
  /-- Every defined transition in `Δ` is a genuine transition of `M.controlNFSM`. -/
  transSound : st.sampled.TransitionSound M φ
  /-- Every recorded sample in `Λ` is a genuine concrete step of `M`. -/
  sampleSound : st.sampled.SampleSound M φ
  /-- Every cached access sequence `A(η)(q, r) = α` replays from homing output `η` to
  `(φ q, r|_Rg)`. -/
  accessSound : ∀ η q rTgt α, st.access η q rTgt = some α →
    ∀ s₀ r₀ a sh rh β s' r',
      M.Exec (s₀, r₀) h a (sh, rh) →
      abstractOutWord a = η →
      M.Exec (sh, rh) α β (s', r') →
      s' = φ q ∧ r'.restrict Rg = rTgt.restrict Rg
  /-- Current register state matches the SUL. -/
  curRegEq : st.curReg = rCur
  /-- Whenever `curState = some q`, `q ∈ states` and the SUL is currently at control state `φ q`. -/
  curStateSound : ∀ q, st.curState = some q → q ∈ st.states ∧ φ q = sCur

/-- Initial empty state of `Backbone` (`main.tex:1053-1054`). -/
def BackboneState.init {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    (r₀ : RegConfig Idx Dom) : BackboneState Idx Dom Rw I PI O PO W where
  homing := HomingTable.empty
  states := ∅
  sampled := ⟨⟨fun _ _ _ ↦ none⟩, fun _ _ _ ↦ ∅⟩
  partialTail := fun _ _ _ _ ↦ none
  access := fun _ _ _ ↦ none
  curState := none
  curReg := r₀

/-- The initial state of `Backbone` satisfies `BackboneInvariant`. -/
theorem BackboneState.init_invariant (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw Rg : Set Idx) (W : Set (List (ConcreteIn I PI)))
    (h : List (ConcreteIn I PI)) (φ : CharState Idx Dom Rw I PI O W → Q)
    (s₀ : Q) (r₀ : RegConfig Idx Dom) :
    BackboneInvariant M hcomp Rw Rg W h φ
      (BackboneState.init (Rw := Rw) (W := W) r₀) s₀ r₀ where
  homingSound := HomingTable.empty_sound M hcomp h W
  statesSound := by intro q hq; exact False.elim hq
  transSound := by
    rw [SampledFSM.transitionSound_iff]
    intro q x y q' hq'
    exact absurd hq' (by simp [BackboneState.init])
  sampleSound := by
    rw [SampledFSM.sampleSound_iff]
    intro q x y smp hsmp
    exact False.elim hsmp
  accessSound := by
    intro η q rTgt α ha
    exact absurd ha (by simp [BackboneState.init])
  curRegEq := rfl
  curStateSound := by
    intro q hq
    exact absurd hq (by simp [BackboneState.init])

/-- Canonical SUL-state recovery function `φ : CharState → Q` for a strong characterization set
`W` (returns the unique `s` with `q = charStateOf s r`, or a default `s₀` outside the image). -/
noncomputable def canonicalStateProj (M : EFSM Q (RegConfig Idx Dom) I PI O PO)
    (hcomp : M.Complete) (Rw : Set Idx) (W : Set (List (ConcreteIn I PI))) (s₀ : Q)
    (q : CharState Idx Dom Rw I PI O W) : Q :=
  let _ := Classical.propDecidable
  if h : ∃ s r, q = M.charStateOf hcomp Rw W s r then h.choose else s₀

/-- On any reachable `charStateOf s r`, `canonicalStateProj` recovers the exact SUL state `s`. -/
theorem canonicalStateProj_charStateOf {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    (hW : IsCharSet M Rw W) (s₀ s : Q) (r : RegConfig Idx Dom) :
    canonicalStateProj M hcomp Rw W s₀ (M.charStateOf hcomp Rw W s r) = s := by
  classical
  have hex : ∃ s' r', M.charStateOf hcomp Rw W s r = M.charStateOf hcomp Rw W s' r' :=
    ⟨s, r, rfl⟩
  simp only [canonicalStateProj, dite_eq_left, hex]
  rcases hex.choose_spec with ⟨r', heq⟩
  exact (M.charStateOf_state_injective hcomp hW heq).1.symm

/-- **Algorithm 2 `Home` Branch (lines 1056–1058, 1033–1036)**:
Updating `BackboneState` after `Home` finishes with homing output `η`, reached configuration
`(sh, rh)`, identified state `q = charStateOf sh rh`, and updated sound table `H'` preserves
`BackboneInvariant`. -/
theorem backboneHomeStep_preserves_inv {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) {Rw Rg : Set Idx} {W : Set (List (ConcreteIn I PI))}
    {h : List (ConcreteIn I PI)} (hW : IsCharSet M Rw W)
    (hhom : IsRegisterHomingSeq M Rg h)
    {s₀ sCur sh : Q} {rCur rh : RegConfig Idx Dom}
    {st : BackboneState Idx Dom Rw I PI O PO W}
    (hinv : BackboneInvariant M hcomp Rw Rg W h
      (canonicalStateProj M hcomp Rw W s₀) st sCur rCur)
    {H' : HomingTable I PI O W} (hH' : H'.Sound M hcomp h)
    {sPre : Q} {rPre : RegConfig Idx Dom} {a : List (ConcreteOut O PO)}
    (hhExec : M.Exec (sPre, rPre) h a (sh, rh)) :
    let q := M.charStateOf hcomp Rw W sh rh
    let η := abstractOutWord a
    let st' : BackboneState Idx Dom Rw I PI O PO W :=
      { st with
        homing := H'
        states := insert q st.states
        access := fun η' q' r' ↦
          let _ := Classical.propDecidable
          if η' = η ∧ q' = q ∧ r' = rh then some [] else st.access η' q' r'
        curState := some q
        curReg := rh }
    BackboneInvariant M hcomp Rw Rg W h (canonicalStateProj M hcomp Rw W s₀) st' sh rh := by
  classical
  dsimp only
  set q := M.charStateOf hcomp Rw W sh rh
  set η := abstractOutWord a
  have hφq : canonicalStateProj M hcomp Rw W s₀ q = sh :=
    canonicalStateProj_charStateOf hcomp hW s₀ sh rh
  refine
    { homingSound := hH'
      statesSound := by
        intro q' hq'
        rcases Set.mem_insert_iff.mp hq' with rfl | hmem
        · exact ⟨rh, by rw [hφq]⟩
        · exact hinv.statesSound q' hmem
      transSound := by
        rw [SampledFSM.transitionSound_iff]
        intro p a b p' hd
        exact SampledFSM.transitionSound_iff.mp hinv.transSound p a b p' hd
      sampleSound := hinv.sampleSound
      accessSound := by
        intro η' q' rTgt α ha s₁ r₁ a₁ sh₁ rh₁ β s' r' hh₁ hη₁ hβ
        by_cases hcond : η' = η ∧ q' = q ∧ rTgt = rh
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Option.some.injEq] at ha
          subst ha
          cases β with
          | nil =>
            rw [EFSM.exec_nil_iff] at hβ
            rcases Prod.mk.inj hβ with ⟨hs', hr'⟩
            subst hs' hr'
            rcases (isRegisterHomingSeq_iff.mp hhom).2 s₁ r₁ sPre rPre a₁ a sh₁ rh₁ sh rTgt
                hh₁ hhExec hη₁ with ⟨hsh, hrg⟩
            exact ⟨hsh.trans hφq.symm, hrg⟩
          | cons _ _ => exact absurd hβ.length_eq (by simp)
        · simp only [hcond, ↓reduceIte] at ha
          exact hinv.accessSound η' q' rTgt α ha s₁ r₁ a₁ sh₁ rh₁ β s' r' hh₁ hη₁ hβ
      curRegEq := rfl
      curStateSound := by
        intro q' hq'
        have hqq : q' = q := (Option.some.inj hq').symm
        subst hqq
        exact ⟨Set.mem_insert _ _, hφq⟩ }

private theorem sampledFSM_update_sound {Q' : Type*}
    {M : EFSM Q (RegConfig Idx Dom) I PI O PO} (hobs : M.Observable)
    {φ : Q' → Q} {F : SampledFSM Q' (RegConfig Idx Dom) I PI O PO}
    (htr : F.TransitionSound M φ) (hsmp : F.SampleSound M φ)
    {q' qTgt : Q'} {r' r₁ : RegConfig Idx Dom}
    {X : ConcreteIn I PI} {Y : ConcreteOut O PO} {s₁ : Q}
    (hstep : M.Step (φ q', r') (X, Y) (s₁, r₁)) (hφTgt : φ qTgt = s₁) :
    let F' : SampledFSM Q' (RegConfig Idx Dom) I PI O PO :=
      { control := ⟨fun p a b ↦
          let _ := Classical.propDecidable
          if p = q' ∧ a = abstractIn X ∧ b = abstractOut Y then some qTgt
          else F.control.delta p a b⟩
        samples := fun p a b ↦
          { s | (p = q' ∧ a = abstractIn X ∧ b = abstractOut Y ∧ s = ⟨r', X, Y, r₁⟩) ∨
            s ∈ F.samples p a b } }
    F'.TransitionSound M φ ∧ F'.SampleSound M φ := by
  classical
  dsimp only
  have hMstep : M.controlNFSM.delta (φ q') (abstractIn X) (abstractOut Y) = some s₁ :=
    hobs.controlNFSM_step hstep
  refine ⟨?_, ?_⟩
  · rw [SampledFSM.transitionSound_iff]
    intro p a b p' hd
    by_cases hc : p = q' ∧ a = abstractIn X ∧ b = abstractOut Y
    · rcases hc with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      simpa [hφTgt] using hMstep
    · simp only [hc, ↓reduceIte] at hd
      exact SampledFSM.transitionSound_iff.mp htr p a b p' hd
  · rw [SampledFSM.sampleSound_iff]
    intro p a b smp hsmp'
    rcases hsmp' with ⟨rfl, rfl, rfl, rfl⟩ | hold
    · refine ⟨rfl, rfl, s₁, hstep, ?_⟩
      intro q₃ hq₃
      simp only [and_self, ↓reduceIte, Option.some.injEq] at hq₃
      subst hq₃
      exact hφTgt.symm
    · rcases SampledFSM.sampleSound_iff.mp hsmp p a b smp hold with ⟨ha, hb, s', hst', hdt'⟩
      refine ⟨ha, hb, s', hst', ?_⟩
      intro q₃ hq₃
      by_cases hc : p = q' ∧ a = abstractIn X ∧ b = abstractOut Y
      · rcases hc with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Option.some.injEq] at hq₃
        subst hq₃
        have hMs' : M.controlNFSM.delta (φ p) (abstractIn X) (abstractOut Y) = some s' := by
          rw [← ha, ← hb]
          exact hobs.controlNFSM_step hst'
        exact (Option.some.inj (hMs'.symm.trans hMstep)).trans hφTgt.symm
      · simp only [hc, ↓reduceIte] at hq₃
        exact hdt' q₃ hq₃

/-- **Algorithm 2 `Ω`/`ω` Self-Loop Branch (lines 1066–1072)**:
When an executed input `X` from `(q', r')` produces a null/refusal output `Y`
(`M.IsNullOutput (abstractOut Y)`), recording the sample in `Λ` and setting
`Δ(q', π(X), π(Y)) := some q'` preserves `BackboneInvariant` and leaves the SUL at `(φ q', r')`. -/
theorem backboneOmegaStep_preserves_inv {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) (hobs : M.Observable)
    {Rw Rg : Set Idx} {W : Set (List (ConcreteIn I PI))} {h : List (ConcreteIn I PI)}
    {φ : CharState Idx Dom Rw I PI O W → Q}
    {st : BackboneState Idx Dom Rw I PI O PO W} {sCur : Q} {rCur : RegConfig Idx Dom}
    (hinv : BackboneInvariant M hcomp Rw Rg W h φ st sCur rCur)
    {q' : CharState Idx Dom Rw I PI O W} (hq' : q' ∈ st.states)
    {r' r₁ : RegConfig Idx Dom} {X : ConcreteIn I PI} {Y : ConcreteOut O PO} {s₁ : Q}
    (hnull : M.IsNullOutput (abstractOut Y))
    (hstep : M.Step (φ q', r') (X, Y) (s₁, r₁)) :
    let x := abstractIn X
    let y := abstractOut Y
    let smp : Sample (RegConfig Idx Dom) I PI O PO := ⟨r', X, Y, r₁⟩
    let st' : BackboneState Idx Dom Rw I PI O PO W :=
      { st with
        sampled :=
          { control := ⟨fun p a b ↦
              let _ := Classical.propDecidable
              if p = q' ∧ a = x ∧ b = y then some q' else st.sampled.control.delta p a b⟩
            samples := fun p a b ↦
              { s | (p = q' ∧ a = x ∧ b = y ∧ s = smp) ∨ s ∈ st.sampled.samples p a b } }
        curState := some q'
        curReg := r' }
    s₁ = φ q' ∧ r₁ = r' ∧ BackboneInvariant M hcomp Rw Rg W h φ st' (φ q') r' := by
  dsimp only
  rcases Y with ⟨y, w⟩
  rw [abstractOut_mk] at hnull
  rcases EFSM.isNullOutput_iff.mp hnull (φ q') r' X w s₁ r₁ hstep with ⟨hs₁, hr₁⟩
  subst hs₁ hr₁
  rcases sampledFSM_update_sound hobs hinv.transSound hinv.sampleSound hstep rfl with
    ⟨htr', hsmp'⟩
  refine ⟨rfl, rfl,
    { homingSound := hinv.homingSound
      statesSound := hinv.statesSound
      transSound := htr'
      sampleSound := hsmp'
      accessSound := hinv.accessSound
      curRegEq := rfl
      curStateSound := by
        intro p hp
        have hpq : p = q' := (Option.some.inj hp).symm
        subst hpq
        exact ⟨hq', rfl⟩ }⟩

/-- **Algorithm 2 Known-Transition Sampling Branch (lines 1081–1089)**:
When `Δ(q', π(X), π(Y)) = some q''` is already fully defined (`q'' ∈ Q`), adding `(r', X, Y, r₁)`
to `Λ(q', π(X), π(Y))` and advancing the current state to `(q'', r₁)` preserves
`BackboneInvariant`. -/
theorem backboneSampleKnownStep_preserves_inv {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) (hobs : M.Observable)
    {Rw Rg : Set Idx} {W : Set (List (ConcreteIn I PI))} {h : List (ConcreteIn I PI)}
    {φ : CharState Idx Dom Rw I PI O W → Q}
    {st : BackboneState Idx Dom Rw I PI O PO W} {sCur : Q} {rCur : RegConfig Idx Dom}
    (hinv : BackboneInvariant M hcomp Rw Rg W h φ st sCur rCur)
    {q' q'' : CharState Idx Dom Rw I PI O W} (hq'' : q'' ∈ st.states)
    {r' r₁ : RegConfig Idx Dom} {X : ConcreteIn I PI} {Y : ConcreteOut O PO} {s₁ : Q}
    (hdef : st.sampled.control.delta q' (abstractIn X) (abstractOut Y) = some q'')
    (hstep : M.Step (φ q', r') (X, Y) (s₁, r₁)) :
    let x := abstractIn X
    let y := abstractOut Y
    let smp : Sample (RegConfig Idx Dom) I PI O PO := ⟨r', X, Y, r₁⟩
    let st' : BackboneState Idx Dom Rw I PI O PO W :=
      { st with
        sampled :=
          { control := st.sampled.control
            samples := fun p a b ↦
              { s | (p = q' ∧ a = x ∧ b = y ∧ s = smp) ∨ s ∈ st.sampled.samples p a b } }
        curState := some q''
        curReg := r₁ }
    s₁ = φ q'' ∧ BackboneInvariant M hcomp Rw Rg W h φ st' s₁ r₁ := by
  dsimp only
  have hMstep : M.controlNFSM.delta (φ q') (abstractIn X) (abstractOut Y) = some s₁ :=
    hobs.controlNFSM_step hstep
  have hMdef : M.controlNFSM.delta (φ q') (abstractIn X) (abstractOut Y) = some (φ q'') :=
    SampledFSM.transitionSound_iff.mp hinv.transSound q' (abstractIn X) (abstractOut Y) q'' hdef
  have hs₁ : s₁ = φ q'' := Option.some.inj (hMstep.symm.trans hMdef)
  refine ⟨hs₁,
    { homingSound := hinv.homingSound
      statesSound := hinv.statesSound
      transSound := by
        have htr := SampledFSM.transitionSound_iff.mp hinv.transSound
        rw [SampledFSM.transitionSound_iff]
        exact htr
      sampleSound := by
        rw [SampledFSM.sampleSound_iff]
        intro p a b smp hsmp
        rcases hsmp with ⟨rfl, rfl, rfl, rfl⟩ | hold
        · refine ⟨rfl, rfl, s₁, hstep, ?_⟩
          intro q₃ hq₃
          exact hs₁.trans (congrArg φ (Option.some.inj (hdef.symm.trans hq₃)))
        · exact SampledFSM.sampleSound_iff.mp hinv.sampleSound p a b smp hold
      accessSound := hinv.accessSound
      curRegEq := rfl
      curStateSound := by
        intro p hp
        have hpq : p = q'' := (Option.some.inj hp).symm
        subst hpq
        exact ⟨hq'', hs₁.symm⟩ }⟩

/-- **Algorithm 2 Tail-Completion Branch (lines 1091–1115)**:
When all `w ∈ W` have been characterized for the tail `(s₁, r₁)` reached by
`(φ q', r') —X/Y→ (s₁, r₁)`, committing `q'' = M.charStateOf hcomp Rw W s₁ r₁` into `Q` and
`Δ(q', π(X), π(Y)) := some q''`, recording `(r', X, Y, r₁)` in `Λ`, and resetting
`curState := none` preserves `BackboneInvariant`. -/
theorem backboneCompleteTailStep_preserves_inv {M : EFSM Q (RegConfig Idx Dom) I PI O PO}
    (hcomp : M.Complete) (hobs : M.Observable)
    {Rw Rg : Set Idx} {W : Set (List (ConcreteIn I PI))} {h : List (ConcreteIn I PI)}
    (hW : IsCharSet M Rw W) {s₀ : Q}
    {st : BackboneState Idx Dom Rw I PI O PO W} {sCur : Q} {rCur : RegConfig Idx Dom}
    (hinv : BackboneInvariant M hcomp Rw Rg W h
      (canonicalStateProj M hcomp Rw W s₀) st sCur rCur)
    {q' : CharState Idx Dom Rw I PI O W}
    {r' r₁ r₂ : RegConfig Idx Dom} {X : ConcreteIn I PI} {Y : ConcreteOut O PO} {s₁ s₂ : Q}
    (hstep : M.Step (canonicalStateProj M hcomp Rw W s₀ q', r') (X, Y) (s₁, r₁)) :
    let q'' := M.charStateOf hcomp Rw W s₁ r₁
    let x := abstractIn X
    let y := abstractOut Y
    let smp : Sample (RegConfig Idx Dom) I PI O PO := ⟨r', X, Y, r₁⟩
    let st' : BackboneState Idx Dom Rw I PI O PO W :=
      { st with
        states := insert q'' st.states
        sampled :=
          { control := ⟨fun p a b ↦
              let _ := Classical.propDecidable
              if p = q' ∧ a = x ∧ b = y then some q'' else st.sampled.control.delta p a b⟩
            samples := fun p a b ↦
              { s | (p = q' ∧ a = x ∧ b = y ∧ s = smp) ∨ s ∈ st.sampled.samples p a b } }
        curState := none
        curReg := r₂ }
    BackboneInvariant M hcomp Rw Rg W h (canonicalStateProj M hcomp Rw W s₀) st' s₂ r₂ := by
  dsimp only
  set φ := canonicalStateProj M hcomp Rw W s₀
  set q'' := M.charStateOf hcomp Rw W s₁ r₁
  have hφq'' : φ q'' = s₁ := canonicalStateProj_charStateOf hcomp hW s₀ s₁ r₁
  rcases sampledFSM_update_sound hobs hinv.transSound hinv.sampleSound hstep hφq'' with
    ⟨htr', hsmp'⟩
  refine
    { homingSound := hinv.homingSound
      statesSound := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hold
        · exact ⟨r₁, by rw [hφq'']⟩
        · exact hinv.statesSound p hold
      transSound := htr'
      sampleSound := hsmp'
      accessSound := hinv.accessSound
      curRegEq := rfl
      curStateSound := by
        intro p hp
        exact absurd hp (by simp) }

/-- Explicit finite learning progress measure for `Backbone` over a finite state pool `Qfin`,
finite abstract alphabets `I, O`, finite characterization set `W`, and finite input sample set
`Is`: counts learned partial-tail entries `(q, x, y, w)` plus sampled `(q, X)` pairs. -/
noncomputable def backboneProgress {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    [Fintype I] [Fintype O] [Fintype W]
    (Qfin : Finset (CharState Idx Dom Rw I PI O W))
    (Is : Finset (ConcreteIn I PI))
    (st : BackboneState Idx Dom Rw I PI O PO W) : ℕ :=
  let tailPairs :=
    (((Qfin ×ˢ (Finset.univ : Finset I)) ×ˢ (Finset.univ : Finset O)) ×ˢ
      (Finset.univ : Finset W)).filter
        (fun p ↦ (st.partialTail p.1.1.1 p.1.1.2 p.1.2 p.2).isSome)
  let samplePairs :=
    @Finset.filter _
      (fun p ↦ ∃ y smp, smp ∈ st.sampled.samples p.1 (abstractIn p.2) y ∧ smp.input = p.2)
      (Classical.decPred _)
      (Qfin ×ˢ Is)
  tailPairs.card + samplePairs.card

/-- **Finite Learning Progress Bound for Algorithm 2 (`Backbone`)**:
On any finite reachable state pool `Qfin` (guaranteed finite by `inferredStates_finite_and_ncard_le`
with `|Qfin| ≤ |Q| * |ReachRw|`), `backboneProgress` is uniformly bounded above by
`|Qfin| * |I| * |O| * |W| + |Qfin| * |Is|`. Consequently, any sequence of `Backbone` learning steps
strictly increasing `backboneProgress` must terminate within this finite bound. -/
theorem backbone_progress_bound {Rw : Set Idx} {W : Set (List (ConcreteIn I PI))}
    [Fintype I] [Fintype O] [Fintype W]
    (Qfin : Finset (CharState Idx Dom Rw I PI O W))
    (Is : Finset (ConcreteIn I PI))
    (st : BackboneState Idx Dom Rw I PI O PO W) :
    backboneProgress Qfin Is st ≤
      Qfin.card * Fintype.card I * Fintype.card O * Fintype.card W + Qfin.card * Is.card := by
  rw [backboneProgress]
  apply Nat.add_le_add
  · calc
      _ ≤ (((Qfin ×ˢ (Finset.univ : Finset I)) ×ˢ (Finset.univ : Finset O)) ×ˢ
            (Finset.univ : Finset W)).card := Finset.card_filter_le _ _
      _ = Qfin.card * Fintype.card I * Fintype.card O * Fintype.card W := by
            simp [Finset.card_product]
  · calc
      (@Finset.filter _
          (fun p ↦ ∃ y smp, smp ∈ st.sampled.samples p.1 (abstractIn p.2) y ∧ smp.input = p.2)
          (Classical.decPred _) (Qfin ×ˢ Is)).card
          ≤ (Qfin ×ˢ Is).card :=
            @Finset.card_filter_le _ (Qfin ×ˢ Is) _ (Classical.decPred _)
      _ = Qfin.card * Is.card := Finset.card_product Qfin Is

end AlgorithmBackbone

/-! ## NFSM Reduction (`reduceFSM`, `main.tex:920, 1302-1304`) -/

section ReduceFSM

variable {Q Q' Reg I O : Type*} {PI : I → Type*} {PO : O → Type*}

/-- An equivalence relation `r` on states of a `ControlNFSM` is an NFSM bisimulation congruence if
it is both an equivalence and a `Cslib.LTS.IsBisimulation` on `N.toLTS`. -/
structure IsNFSMBisimCongruence (N : ControlNFSM Q I O) (r : Q → Q → Prop) : Prop where
  /-- `r` is an equivalence relation on `Q`. -/
  equiv : Equivalence r
  /-- `r` is a bisimulation on `N.toLTS`. -/
  bisim : Cslib.LTS.IsBisimulation N.toLTS N.toLTS r

/-- An equivalence relation `r` on states of a `SampledFSM` is sample-compatible if merged states
have no conflicting concrete output or successor-register observations on identical `(r, X)` pairs
(`main.tex:920`). -/
def IsSampleCompatible (S : SampledFSM Q Reg I PI O PO) (r : Q → Q → Prop) : Prop :=
  ∀ q₁ q₂ x y₁ y₂ smp₁ smp₂,
    r q₁ q₂ →
    smp₁ ∈ S.samples q₁ x y₁ →
    smp₂ ∈ S.samples q₂ x y₂ →
    smp₁.regBefore = smp₂.regBefore →
    smp₁.input = smp₂.input →
    smp₁.output = smp₂.output ∧ smp₁.regAfter = smp₂.regAfter

/-- A compatible reduction relation for `reduceFSM` combines an NFSM bisimulation congruence with
sample compatibility (`main.tex:920, 1302`). -/
structure IsCompatibleReduction (S : SampledFSM Q Reg I PI O PO) (r : Q → Q → Prop) : Prop where
  /-- Control-level NFSM bisimulation congruence. -/
  cong : IsNFSMBisimCongruence S.control r
  /-- Concrete sample compatibility. -/
  compat : IsSampleCompatible S r

/-- Setoid induced by a compatible reduction relation. -/
abbrev reductionSetoid (S : SampledFSM Q Reg I PI O PO) (r : Q → Q → Prop)
    (hRed : IsCompatibleReduction S r) : Setoid Q :=
  ⟨r, hRed.cong.equiv⟩

/-- Quotient control NFSM constructed by `reduceFSM` (`main.tex:920, 1302`). -/
def reduceControlNFSM (N : ControlNFSM Q I O) (r : Q → Q → Prop)
    (hCong : IsNFSMBisimCongruence N r) : ControlNFSM (Quotient ⟨r, hCong.equiv⟩) I O where
  delta qBar x y :=
    Quotient.liftOn qBar
      (fun q ↦ (N.delta q x y).map (Quotient.mk ⟨r, hCong.equiv⟩))
      (by
        intro q₁ q₂ hr
        cases h₁ : N.delta q₁ x y with
        | none =>
          cases h₂ : N.delta q₂ x y with
          | none => rfl
          | some q₂' =>
            have htr₂ : N.toLTS.Tr q₂ (x, y) q₂' :=
              (ControlNFSM.toLTS_tr_iff N q₂ q₂' (x, y)).mpr h₂
            rcases (hCong.bisim hr (x, y)).2 q₂' htr₂ with ⟨q₁', h₁', _⟩
            rw [ControlNFSM.toLTS_tr_iff, h₁] at h₁'
            exact absurd h₁' (by simp)
        | some q₁' =>
          have htr₁ : N.toLTS.Tr q₁ (x, y) q₁' :=
            (ControlNFSM.toLTS_tr_iff N q₁ q₁' (x, y)).mpr h₁
          rcases (hCong.bisim hr (x, y)).1 q₁' htr₁ with ⟨q₂', h₂', hr'⟩
          rw [ControlNFSM.toLTS_tr_iff] at h₂'
          rw [h₂']
          exact congrArg some (Quotient.sound hr'))

/-- Quotient sampled FSM constructed by `reduceFSM` (`main.tex:920, 1302`). -/
def reduceFSM (S : SampledFSM Q Reg I PI O PO) (r : Q → Q → Prop)
    (hRed : IsCompatibleReduction S r) :
    SampledFSM (Quotient (reductionSetoid S r hRed)) Reg I PI O PO where
  control := reduceControlNFSM S.control r hRed.cong
  samples qBar x y := { smp | ∃ q, Quotient.mk (reductionSetoid S r hRed) q = qBar ∧
    smp ∈ S.samples q x y }

/-- Transition characterization of `reduceControlNFSM` on quotient classes. -/
theorem reduceControlNFSM_delta_mk (N : ControlNFSM Q I O) (r : Q → Q → Prop)
    (hCong : IsNFSMBisimCongruence N r) (q : Q) (x : I) (y : O) :
    (reduceControlNFSM N r hCong).delta (Quotient.mk ⟨r, hCong.equiv⟩ q) x y =
      (N.delta q x y).map (Quotient.mk ⟨r, hCong.equiv⟩) := by
  rfl

/-- **Soundness of `reduceFSM` via `Cslib.LTS.Bisimilarity` and `Cslib.LTS.TraceEq`
(`main.tex:920, 1302`)**:
The quotient projection `q ↦ ⟦q⟧` is a bisimulation between `S.control.toLTS` and
`(reduceFSM S r hRed).control.toLTS`, so every state `q` is both bisimilar and trace-equivalent
to its reduced class `⟦q⟧`. -/
theorem reduceFSM_bisimilar (S : SampledFSM Q Reg I PI O PO) (r : Q → Q → Prop)
    (hRed : IsCompatibleReduction S r) (q : Q) :
    Cslib.LTS.Bisimilarity S.control.toLTS (reduceFSM S r hRed).control.toLTS
      q (Quotient.mk (reductionSetoid S r hRed) q) ∧
    Cslib.LTS.TraceEq S.control.toLTS (reduceFSM S r hRed).control.toLTS
      q (Quotient.mk (reductionSetoid S r hRed) q) := by
  let s := reductionSetoid S r hRed
  let rel : Q → Quotient s → Prop := fun q₁ qBar ↦ Quotient.mk s q₁ = qBar
  have hbisim : Cslib.LTS.IsBisimulation S.control.toLTS
      (reduceFSM S r hRed).control.toLTS rel := by
    intro q₁ qBar hrel ⟨x, y⟩
    subst hrel
    constructor
    · intro q₁' htr
      rw [ControlNFSM.toLTS_tr_iff] at htr
      refine ⟨Quotient.mk s q₁', ?_, rfl⟩
      rw [ControlNFSM.toLTS_tr_iff]
      change (reduceControlNFSM S.control r hRed.cong).delta (Quotient.mk s q₁) x y =
        some (Quotient.mk s q₁')
      rw [reduceControlNFSM_delta_mk, htr]
      rfl
    · intro qBar' htr
      rw [ControlNFSM.toLTS_tr_iff] at htr
      change (reduceControlNFSM S.control r hRed.cong).delta (Quotient.mk s q₁) x y = some qBar'
        at htr
      rw [reduceControlNFSM_delta_mk] at htr
      cases hd : S.control.delta q₁ x y with
      | none => simp [hd] at htr
      | some q₁' =>
        simp only [hd, Option.map_some, Option.some.injEq] at htr
        exact ⟨q₁', ControlNFSM.toLTS_tr_iff S.control q₁ q₁' (x, y) |>.mpr hd, htr⟩
  have hB : Cslib.LTS.Bisimilarity S.control.toLTS (reduceFSM S r hRed).control.toLTS
      q (Quotient.mk s q) := ⟨rel, rfl, hbisim⟩
  exact ⟨hB, hbisim.traceEq rfl⟩

/-- **Canonical SUL-Kernel Reduction Theorem (`main.tex:920, 962`)**:
For any deterministic observable SUL `M` and sound sampled FSM `S` whose learned abstract
transitions agree on copies of the same SUL state (i.e., `φ q₁ = φ q₂` implies identical enabled
`(x, y)` transitions), the SUL-state equivalence `fun q₁ q₂ ↦ φ q₁ = φ q₂` is a compatible
reduction for `S`, and the reduced sampled FSM inherits `TransitionSound` and `SampleSound` via
the quotient lift of `φ`. -/
theorem sulKernel_isCompatibleReduction {M : EFSM Q' Reg I PI O PO} {φ : Q → Q'}
    {S : SampledFSM Q Reg I PI O PO}
    (hdet : M.Deterministic) (hobs : M.Observable)
    (htr : S.TransitionSound M φ) (hsmp : S.SampleSound M φ)
    (hbal : ∀ q₁ q₂ x y, φ q₁ = φ q₂ →
      ((S.control.delta q₁ x y).isSome ↔ (S.control.delta q₂ x y).isSome)) :
    ∃ hRed : IsCompatibleReduction S (fun q₁ q₂ ↦ φ q₁ = φ q₂),
      let φBar : Quotient (reductionSetoid S (fun q₁ q₂ ↦ φ q₁ = φ q₂) hRed) → Q' :=
        Quotient.lift φ (fun _ _ h ↦ h)
      (reduceFSM S (fun q₁ q₂ ↦ φ q₁ = φ q₂) hRed).TransitionSound M φBar ∧
      (reduceFSM S (fun q₁ q₂ ↦ φ q₁ = φ q₂) hRed).SampleSound M φBar := by
  have heqv : Equivalence (fun q₁ q₂ : Q ↦ φ q₁ = φ q₂) :=
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  have hbisim : Cslib.LTS.IsBisimulation S.control.toLTS S.control.toLTS
      (fun q₁ q₂ ↦ φ q₁ = φ q₂) := by
    intro q₁ q₂ hφ ⟨x, y⟩
    constructor
    · intro q₁' h₁
      rw [ControlNFSM.toLTS_tr_iff] at h₁
      have hs₂ : (S.control.delta q₂ x y).isSome = true := (hbal q₁ q₂ x y hφ).mp (by simp [h₁])
      cases h₂ : S.control.delta q₂ x y with
      | none => simp [h₂] at hs₂
      | some q₂' =>
        refine ⟨q₂', ControlNFSM.toLTS_tr_iff S.control q₂ q₂' (x, y) |>.mpr h₂, ?_⟩
        have hm₁ := SampledFSM.transitionSound_iff.mp htr q₁ x y q₁' h₁
        have hm₂ := SampledFSM.transitionSound_iff.mp htr q₂ x y q₂' h₂
        rw [hφ] at hm₁
        exact Option.some.inj (hm₁.symm.trans hm₂)
    · intro q₂' h₂
      rw [ControlNFSM.toLTS_tr_iff] at h₂
      have hs₁ : (S.control.delta q₁ x y).isSome = true := (hbal q₁ q₂ x y hφ).mpr (by simp [h₂])
      cases h₁ : S.control.delta q₁ x y with
      | none => simp [h₁] at hs₁
      | some q₁' =>
        refine ⟨q₁', ControlNFSM.toLTS_tr_iff S.control q₁ q₁' (x, y) |>.mpr h₁, ?_⟩
        have hm₁ := SampledFSM.transitionSound_iff.mp htr q₁ x y q₁' h₁
        have hm₂ := SampledFSM.transitionSound_iff.mp htr q₂ x y q₂' h₂
        rw [hφ] at hm₁
        exact Option.some.inj (hm₁.symm.trans hm₂)
  have hcompat : IsSampleCompatible S (fun q₁ q₂ ↦ φ q₁ = φ q₂) := by
    intro q₁ q₂ x y₁ y₂ smp₁ smp₂ hφ hs₁ hs₂ hr hx
    rcases SampledFSM.sampleSound_iff.mp hsmp q₁ x y₁ smp₁ hs₁ with ⟨_, _, s₁', hst₁, _⟩
    rcases SampledFSM.sampleSound_iff.mp hsmp q₂ x y₂ smp₂ hs₂ with ⟨_, _, s₂', hst₂, _⟩
    rw [hφ, hr, hx] at hst₁
    rcases EFSM.deterministic_iff.mp hdet (φ q₂, smp₂.regBefore) smp₂.input
        smp₁.output (s₁', smp₁.regAfter) smp₂.output (s₂', smp₂.regAfter) hst₁ hst₂ with
      ⟨hout, hcfg⟩
    exact ⟨hout, (Prod.mk.inj hcfg).2⟩
  let hRed : IsCompatibleReduction S (fun q₁ q₂ ↦ φ q₁ = φ q₂) := ⟨⟨heqv, hbisim⟩, hcompat⟩
  refine ⟨hRed, ?_, ?_⟩
  · rw [SampledFSM.transitionSound_iff]
    intro qBar x y qBar' hd
    refine Quotient.inductionOn qBar (fun q hd ↦ ?_) hd
    change (reduceControlNFSM S.control _ hRed.cong).delta (Quotient.mk _ q) x y = some qBar' at hd
    rw [reduceControlNFSM_delta_mk] at hd
    cases hq : S.control.delta q x y with
    | none => simp [hq] at hd
    | some q' =>
      simp only [hq, Option.map_some] at hd
      have hEq : Quotient.mk (reductionSetoid S (fun q₁ q₂ ↦ φ q₁ = φ q₂) hRed) q' = qBar' :=
        Option.some.inj hd
      subst hEq
      exact SampledFSM.transitionSound_iff.mp htr q x y q' hq
  · rw [SampledFSM.sampleSound_iff]
    intro qBar x y smp ⟨q, hmk, hs⟩
    subst hmk
    rcases SampledFSM.sampleSound_iff.mp hsmp q x y smp hs with ⟨ha, hb, s', hst, _⟩
    refine ⟨ha, hb, s', hst, ?_⟩
    intro qBar' hd
    change (reduceControlNFSM S.control _ hRed.cong).delta (Quotient.mk _ q) x y = some qBar' at hd
    rw [reduceControlNFSM_delta_mk] at hd
    cases hq : S.control.delta q x y with
    | none => simp [hq] at hd
    | some q' =>
      simp only [hq, Option.map_some] at hd
      have hEq : Quotient.mk (reductionSetoid S (fun q₁ q₂ ↦ φ q₁ = φ q₂) hRed) q' = qBar' :=
        Option.some.inj hd
      subst hEq
      have hMs' : M.controlNFSM.delta (φ q) x y = some s' := by
        rw [← ha, ← hb]
        exact hobs.controlNFSM_step hst
      have hMq' := SampledFSM.transitionSound_iff.mp htr q x y q' hq
      exact Option.some.inj (hMs'.symm.trans hMq')

/-- Partial compatible partition of a partially specified sampled FSM (allowing states with
disjoint defined inputs to be merged as in `reduceFSM`, `main.tex:1302-1304`). -/
def IsPartialCompatiblePartition (S : SampledFSM Q Reg I PI O PO) (r : Q → Q → Prop) : Prop :=
  Equivalence r ∧
  IsSampleCompatible S r ∧
  ∀ q₁ q₂ x y q₁' q₂', r q₁ q₂ →
    S.control.delta q₁ x y = some q₁' → S.control.delta q₂ x y = some q₂' → r q₁' q₂'

private def nonUniqueSampledFSM :
    SampledFSM (Fin 3) Unit Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit) where
  control :=
    { delta := fun q _ y ↦
        match q, y with
        | 0, false => some 0
        | 2, true => some 2
        | _, _ => none }
  samples := fun q _ y ↦
    match q, y with
    | 0, false => {⟨(), ⟨(), ()⟩, ⟨false, ()⟩, ()⟩}
    | 2, true => {⟨(), ⟨(), ()⟩, ⟨true, ()⟩, ()⟩}
    | _, _ => ∅

private theorem nonUnique_mem_samples_iff (q : Fin 3) (x : Unit) (y : Bool)
    (smp : Sample Unit Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) :
    smp ∈ nonUniqueSampledFSM.samples q x y ↔
      (q = 0 ∧ y = false ∧ smp = ⟨(), ⟨(), ()⟩, ⟨false, ()⟩, ()⟩) ∨
      (q = 2 ∧ y = true ∧ smp = ⟨(), ⟨(), ()⟩, ⟨true, ()⟩, ()⟩) := by
  fin_cases q <;> cases y <;> simp [nonUniqueSampledFSM]

private theorem nonUnique_delta_eq_some_iff (q q' : Fin 3) (x : Unit) (y : Bool) :
    nonUniqueSampledFSM.control.delta q x y = some q' ↔
      (q = 0 ∧ y = false ∧ q' = 0) ∨ (q = 2 ∧ y = true ∧ q' = 2) := by
  fin_cases q <;> cases y <;> simp [nonUniqueSampledFSM, eq_comm]

/-- **Non-Uniqueness of Minimal Compatible Reductions (Algorithm 4, `main.tex:1304`)**:
Directly formalizes the comment *"Reduce, not Minimize, as there is no unique minimum"* at
`main.tex:1304`. There exists a 3-state partially specified sampled FSM admitting two distinct
maximal (i.e., minimal-state-count, 2-class) compatible equivalence relations `r₁` (merging
`{0, 1}`) and `r₂` (merging `{1, 2}`), while no compatible partition merges `0` and `2` into a
1-state machine. -/
theorem exists_nonunique_minimal_compatible_reduction :
    ∃ (S : SampledFSM (Fin 3) Unit Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit))
      (r₁ r₂ : Fin 3 → Fin 3 → Prop),
      IsPartialCompatiblePartition S r₁ ∧
      IsPartialCompatiblePartition S r₂ ∧
      r₁ ≠ r₂ ∧
      (∀ r, IsPartialCompatiblePartition S r → ¬ r 0 2) ∧
      (∀ r, IsPartialCompatiblePartition S r → (∀ a b, r₁ a b → r a b) → r = r₁) ∧
      (∀ r, IsPartialCompatiblePartition S r → (∀ a b, r₂ a b → r a b) → r = r₂) := by
  let r₁ : Fin 3 → Fin 3 → Prop := fun a b ↦ (a = 2 ↔ b = 2)
  let r₂ : Fin 3 → Fin 3 → Prop := fun a b ↦ (a = 0 ↔ b = 0)
  have hno02 : ∀ r, IsPartialCompatiblePartition nonUniqueSampledFSM r → ¬ r 0 2 := by
    intro r hr h02
    have h0 : (⟨(), ⟨(), ()⟩, ⟨false, ()⟩, ()⟩ :
        Sample Unit Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        nonUniqueSampledFSM.samples 0 () false := rfl
    have h2 : (⟨(), ⟨(), ()⟩, ⟨true, ()⟩, ()⟩ :
        Sample Unit Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        nonUniqueSampledFSM.samples 2 () true := rfl
    have hc := (hr.2.1 0 2 () false true _ _ h02 h0 h2 rfl rfl).1
    exact absurd (congrArg Sigma.fst hc) (by decide)
  have hr₁ : IsPartialCompatiblePartition nonUniqueSampledFSM r₁ := by
    refine ⟨⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, ?_, ?_⟩
    · intro q₁ q₂ x y₁ y₂ smp₁ smp₂ hr hs₁ hs₂ _ _
      rw [nonUnique_mem_samples_iff] at hs₁ hs₂
      rcases hs₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hs₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (hr.mpr rfl) (by decide)
      · exact absurd (hr.mp rfl) (by decide)
      · exact ⟨rfl, rfl⟩
    · intro q₁ q₂ x y q₁' q₂' hr hd₁ hd₂
      rw [nonUnique_delta_eq_some_iff] at hd₁ hd₂
      rcases hd₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hd₂ with ⟨rfl, hy, rfl⟩ | ⟨rfl, hy, rfl⟩
      · exact hr
      · exact absurd hy (by decide)
      · exact absurd hy (by decide)
      · exact hr
  have hr₂ : IsPartialCompatiblePartition nonUniqueSampledFSM r₂ := by
    refine ⟨⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, ?_, ?_⟩
    · intro q₁ q₂ x y₁ y₂ smp₁ smp₂ hr hs₁ hs₂ _ _
      rw [nonUnique_mem_samples_iff] at hs₁ hs₂
      rcases hs₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hs₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (hr.mp rfl) (by decide)
      · exact absurd (hr.mpr rfl) (by decide)
      · exact ⟨rfl, rfl⟩
    · intro q₁ q₂ x y q₁' q₂' hr hd₁ hd₂
      rw [nonUnique_delta_eq_some_iff] at hd₁ hd₂
      rcases hd₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hd₂ with ⟨rfl, hy, rfl⟩ | ⟨rfl, hy, rfl⟩
      · exact hr
      · exact absurd hy (by decide)
      · exact absurd hy (by decide)
      · exact hr
  refine ⟨nonUniqueSampledFSM, r₁, r₂, hr₁, hr₂, ?_, hno02, ?_, ?_⟩
  · intro heq
    have h01 : r₁ 0 1 := by simp [r₁]
    rw [heq] at h01
    simp [r₂] at h01
  · intro r hr hsub
    funext a b
    apply propext
    refine ⟨fun hab ↦ ?_, fun hab ↦ hsub a b hab⟩
    have h01 : r 0 1 := hsub 0 1 (by simp [r₁])
    fin_cases a <;> fin_cases b
    · simp [r₁]
    · simp [r₁]
    · exact absurd hab (hno02 r hr)
    · simp [r₁]
    · simp [r₁]
    · exact absurd (hr.1.3 h01 hab) (hno02 r hr)
    · exact absurd (hr.1.2 hab) (hno02 r hr)
    · exact absurd (hr.1.3 h01 (hr.1.2 hab)) (hno02 r hr)
    · simp [r₁]
  · intro r hr hsub
    funext a b
    apply propext
    refine ⟨fun hab ↦ ?_, fun hab ↦ hsub a b hab⟩
    have h12 : r 1 2 := hsub 1 2 (by simp [r₂])
    fin_cases a <;> fin_cases b
    · simp [r₂]
    · exact absurd (hr.1.3 hab h12) (hno02 r hr)
    · exact absurd hab (hno02 r hr)
    · exact absurd (hr.1.3 (hr.1.2 hab) h12) (hno02 r hr)
    · simp [r₂]
    · simp [r₂]
    · exact absurd (hr.1.2 hab) (hno02 r hr)
    · simp [r₂]
    · simp [r₂]

end ReduceFSM

/-! ## Algorithm 4: `ehW` Outer MAT Loop (`main.tex:389, 1236-1322`) -/

section AlgorithmEhW

variable {Q Q' Reg I O : Type*} {PI : I → Type*} {PO : O → Type*}

/-- Minimally Adequate Teacher (MAT) equivalence oracle (`main.tex:389, 1310-1311`) comparing a
proposed EFSM hypothesis `(H, cfgH)` against the SUL `(M, cfgSUL)`. -/
structure MATOracle (M : EFSM Q' Reg I PI O PO) (cfgSUL : Q' × Reg)
    (H : EFSM Q Reg I PI O PO) (cfgH : Q × Reg) where
  /-- Returns `none` if equivalent, or `some ce` with a distinguishing concrete input sequence. -/
  query : Option (List (ConcreteIn I PI))
  /-- Returning `none` certifies concrete trace equivalence `Cslib.LTS.TraceEq`. -/
  sound_none : query = none → Cslib.LTS.TraceEq H.toLTS M.toLTS cfgH cfgSUL
  /-- Returning `some ce` certifies that `ce` produces different concrete outputs on `H` and `M`. -/
  sound_some : ∀ ce, query = some ce →
    ∃ ysH ysM cfgH' cfgM',
      H.Exec cfgH ce ysH cfgH' ∧ M.Exec cfgSUL ce ysM cfgM' ∧ ysH ≠ ysM

/-- **Algorithm 4 (`ehW`) Termination Soundness (`main.tex:1306-1319`)**:
When Algorithm 4's outer repeat-until loop exits with no counterexample found
(`oracle.query = none`) on deterministic hypothesis `H` and deterministic SUL `M`, the returned
EFSM `H` is both concretely trace-equivalent (`Cslib.LTS.TraceEq`) and bisimilar
(`Cslib.LTS.Bisimilarity`) to the SUL `M` from `(cfgH, cfgSUL)`. -/
theorem ehW_termination_sound {M : EFSM Q' Reg I PI O PO} {H : EFSM Q Reg I PI O PO}
    (hdetM : M.Deterministic) (hdetH : H.Deterministic)
    {cfgSUL : Q' × Reg} {cfgH : Q × Reg}
    (oracle : MATOracle M cfgSUL H cfgH) (hnone : oracle.query = none) :
    Cslib.LTS.TraceEq H.toLTS M.toLTS cfgH cfgSUL ∧
      Cslib.LTS.Bisimilarity H.toLTS M.toLTS cfgH cfgSUL := by
  have htr := oracle.sound_none hnone
  exact ⟨htr, (bisimilarity_iff_traceEq_of_deterministic hdetH hdetM cfgH cfgSUL).mpr htr⟩

/-- Adding a single observed concrete transition sample `(r, X, Y, r')` to a sampled FSM `S`. -/
def SampledFSM.addSample (S : SampledFSM Q Reg I PI O PO)
    (q : Q) (smp : Sample Reg I PI O PO) : SampledFSM Q Reg I PI O PO where
  control := S.control
  samples p x y :=
    { s | (p = q ∧ x = abstractIn smp.input ∧ y = abstractOut smp.output ∧ s = smp) ∨
      s ∈ S.samples p x y }

/-- **Data Counterexample Refutation Theorem (Algorithm 4, `main.tex:1306-1312`)**:
If a deterministic hypothesis `H` disagrees with a concrete step `(q, r) —X/Y_M→ (q', r_M')` of
the SUL on concrete output (`Y_M ≠ Y_H`, e.g., the `Serve(tea)` vs `Serve(coffee)` data
counterexample in `fig:trace-c` steps 38–39, `main.tex:906-924`), then adding that observed
transition sample to `S` rules out `H` from `EFSM.ConsistentWithSamples`. -/
theorem dataCounterexample_refutes_consistent_hypothesis
    {H : EFSM Q Reg I PI O PO} (hdetH : H.Deterministic)
    (S : SampledFSM Q Reg I PI O PO)
    {q qH : Q} {r rH rM : Reg} {X : ConcreteIn I PI} {YH YM : ConcreteOut O PO}
    (hstepH : H.Step (q, r) (X, YH) (qH, rH)) (hne : YM ≠ YH) :
    ¬ H.ConsistentWithSamples (S.addSample q ⟨r, X, YM, rM⟩) := by
  intro hcons
  have hmem : (⟨r, X, YM, rM⟩ : Sample Reg I PI O PO) ∈
      (S.addSample q ⟨r, X, YM, rM⟩).samples q (abstractIn X) (abstractOut YM) :=
    Or.inl ⟨rfl, rfl, rfl, rfl⟩
  rcases EFSM.consistentWithSamples_iff.mp hcons q (abstractIn X) (abstractOut YM)
      ⟨r, X, YM, rM⟩ hmem with ⟨q', hstepM, _⟩
  have heq := (EFSM.deterministic_iff.mp hdetH (q, r) X YM (q', rM) YH (qH, rH) hstepM hstepH).1
  exact hne heq

end AlgorithmEhW

end Papers.arxiv_2406_07040

end
