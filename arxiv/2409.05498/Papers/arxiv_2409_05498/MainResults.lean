module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catalin Dima, Mariem Hammami, Youssouf
   Oualhadj, Régine Laleau, "Deciding the synthesis problem for hybrid games through
   bisimulation", arXiv:2409.05498v1, https://arxiv.org/abs/2409.05498v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05498.SingularToStopwatch
public import Papers.arxiv_2409_05498.StopwatchToUpdatable
public import Papers.arxiv_2409_05498.UpdatableToTimed

import Mathlib.Tactic.Linarith

/-!
# Section 6: End-to-End Reduction from Initialized Singular Games to Timed Games

Composes Sections 3, 4 (with the compact-interval guard repair), and 5 of Dima, Hammami,
Oualhadj, and Laleau (`arXiv:2409.05498v1`) to establish the main results (`main.tex:115-121`,
`main.tex:1041-1073`):

- `singularToTimed`: maps any initialized singular game `𝒢_S` to a finite-location timed
  turn-based game `𝒢_T` whose clocks are only reset to `0`.
- `singularToTimed_witnessesBisim` and `singular_bisimilar_timed`: `T(𝒢_S)` and `T(𝒢_T)` are
  alternating bisimilar via `γ₁ ∘ β^{\mathrm{rep}} ∘ γ₂`.
- `synthesis_equivalence`: for any edge-deterministic initialized singular game `𝒢_S` and any
  trace property `P ⊆ Obs^ω`, Player 1 has an admissible strategy satisfying `P` in `T(𝒢_S)` if
  and only if Player 1 has an admissible strategy satisfying `P` in `T(𝒢_T)`.
- `nontrivialGame_joint_witness`: unconditional joint non-vacuity witness on a concrete 2-player,
  2-variable initialized singular game featuring negative (`-2`), fractional (`3 / 2`), and zero
  (`0`) rational flows, both reset and non-reset variables, and an explicit admissible strategy.
-/

public section

namespace Papers.arxiv_2409_05498

open Cslib

section MainComposition

variable {L₁ L₂ X Act Obs : Type*}

/-- Player 1 location type of the timed game constructed from `G`. -/
public abbrev TimedLoc₁ [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) : Type _ :=
  (L₁ × MemFun (toStopwatch G)) × OffsetFun (toUpdatableTimedRep (toStopwatch G))

/-- Player 2 location type of the timed game constructed from `G`. -/
public abbrev TimedLoc₂ [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) : Type _ :=
  (L₂ × MemFun (toStopwatch G)) × OffsetFun (toUpdatableTimedRep (toStopwatch G))

/-- End-to-end transformation `𝒢_S ↦ 𝒢_W ↦ 𝒢_U^{\mathrm{rep}} ↦ 𝒢_T` sending any initialized
singular game `G` to a timed turn-based game (`main.tex:1042-1073`). -/
public noncomputable def singularToTimed [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame (TimedLoc₁ G) (TimedLoc₂ G) X Act Obs :=
  toTimed (toUpdatableTimedRep (toStopwatch G))

/-- The resulting game `singularToTimed G` is a timed turn-based game (`flow = 1`, resets only to
`0`). -/
public theorem singularToTimed_isTimedGame [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    (singularToTimed G).IsTimedGame :=
  toTimed_isTimedGame (toUpdatableTimedRep (toStopwatch G))

/-- The Player 1 location set of `singularToTimed G` is finite whenever `L₁` and `X` are finite. -/
public theorem singularToTimed_finite_L₁ [Finite L₁] [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Finite (TimedLoc₁ G) := by
  have : Finite (MemFun (toStopwatch G)) := memFun_finite (toStopwatch G)
  have : Finite (OffsetFun (toUpdatableTimedRep (toStopwatch G))) :=
    offsetFun_finite (toUpdatableTimedRep (toStopwatch G))
  infer_instance

/-- The Player 2 location set of `singularToTimed G` is finite whenever `L₂` and `X` are finite. -/
public theorem singularToTimed_finite_L₂ [Finite L₂] [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Finite (TimedLoc₂ G) := by
  have : Finite (MemFun (toStopwatch G)) := memFun_finite (toStopwatch G)
  have : Finite (OffsetFun (toUpdatableTimedRep (toStopwatch G))) :=
    offsetFun_finite (toUpdatableTimedRep (toStopwatch G))
  infer_instance

/-- The end-to-end reduction preserves syntactic edge determinism. -/
public theorem singularToTimed_edgeDeterministic [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hdet : G.EdgeDeterministic) :
    (singularToTimed G).EdgeDeterministic :=
  toTimed_edgeDeterministic
    (toUpdatableTimedRep_edgeDeterministic (toStopwatch_edgeDeterministic hdet))

/-- Explicit composite alternating bisimulation relation `γ₁ ∘ β^{\mathrm{rep}} ∘ γ₂` between
`T(𝒢_S)` and `T(𝒢_T)` (`main.tex:1052-1071`). -/
public def singularToTimedRel [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Config L₁ L₂ X → Config (TimedLoc₁ G) (TimedLoc₂ G) X → Prop :=
  Relation.Comp (gamma1Rel G)
    (Relation.Comp (betaRepRel (toStopwatch G))
      (gamma2Rel (toUpdatableTimedRep (toStopwatch G))))

/-- **Main Theorem (Explicit Witness, `main.tex:1042-1072`)**:
`γ₁ ∘ β^{\mathrm{rep}} ∘ γ₂` witnesses alternating bisimilarity between `T(𝒢_S)` and
`T(singularToTimed 𝒢_S)`. -/
public theorem singularToTimed_witnessesBisim [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesBisim G (singularToTimed G) (singularToTimedRel G) := by
  have h1 : WitnessesBisim G (toStopwatch G) (gamma1Rel G) :=
    gamma1_witnessesBisim G
  have h2 : WitnessesBisim (toStopwatch G) (toUpdatableTimedRep (toStopwatch G))
      (betaRepRel (toStopwatch G)) :=
    betaRep_witnessesBisim (toStopwatch_isStopwatchGame G)
  have h3 : WitnessesBisim (toUpdatableTimedRep (toStopwatch G)) (singularToTimed G)
      (gamma2Rel (toUpdatableTimedRep (toStopwatch G))) :=
    gamma2_witnessesBisim (toUpdatableTimedRep_isUpdatableTimedGame (toStopwatch G))
  exact h1.comp (h2.comp h3)

/-- **Main Theorem (`main.tex:1042`)**:
Every initialized singular game `𝒢_S` is alternating bisimilar to a timed turn-based game `𝒢_T`. -/
public theorem singular_bisimilar_timed [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Bisimilar G (singularToTimed G) :=
  bisimilar_iff.mpr ⟨singularToTimedRel G, singularToTimed_witnessesBisim G⟩

/-- **Controller Synthesis Reduction Corollary (`main.tex:118-121`, `352-356`, `1044`)**:
for any edge-deterministic initialized singular game `𝒢_S` and any trace property `P ⊆ Obs^ω`,
Player 1 has an admissible strategy satisfying `P` in `T(𝒢_S)` if and only if Player 1 has an
admissible strategy satisfying `P` in the timed turn-based game `T(singularToTimed 𝒢_S)`. -/
public theorem synthesis_equivalence [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hdet : G.EdgeDeterministic)
    (P : Set (ωSequence Obs)) :
    (∃ σ₁ : InitializedSingularGame.Strategy L₁ L₂ X Act,
        G.IsAdmissibleP1Strategy σ₁ ∧ G.SatisfiesProperty σ₁ P) ↔
    (∃ σ₁' : InitializedSingularGame.Strategy (TimedLoc₁ G) (TimedLoc₂ G) X Act,
        (singularToTimed G).IsAdmissibleP1Strategy σ₁' ∧
        (singularToTimed G).SatisfiesProperty σ₁' P) := by
  have hbis := singularToTimed_witnessesBisim G
  have hdetG : G.lts.Deterministic := hdet.lts_deterministic
  have hdetT : (singularToTimed G).lts.Deterministic :=
    (singularToTimed_edgeDeterministic hdet).lts_deterministic
  constructor
  · rintro ⟨σ₁, hadm, hsat⟩
    exact satisfiesProperty_of_simulates hdetT (simulates_iff.mpr ⟨_, hbis.forward⟩) hadm hsat
  · rintro ⟨σ₁', hadm', hsat'⟩
    exact satisfiesProperty_of_simulates hdetG (simulates_iff.mpr ⟨_, hbis.backward⟩) hadm' hsat'

end MainComposition

section NonVacuityWitness

/-- Concrete non-degenerate 2-player, 2-variable initialized singular game with:
- two Player 1 locations (`Fin 2`), one Player 2 location (`Fin 1`),
- negative rational flow `-2`, positive fractional flow `3 / 2`, unit flow `1`, and zero flow `0`,
- both reset and non-reset transitions respecting the initialization invariant. -/
public def nontrivialGame :
    InitializedSingularGame (Fin 2) (Fin 1) (Fin 2) (Fin 2) (Fin 3) where
  initLoc := 0
  lbl
    | Sum.inl 0 => 0
    | Sum.inr 0 => 1
    | Sum.inl 1 => 2
  flow
    | Sum.inl 0, 0 => -2
    | Sum.inl 0, 1 => 0
    | Sum.inr 0, 0 => 3 / 2
    | Sum.inr 0, 1 => 1
    | Sum.inl 1, 0 => 0
    | Sum.inl 1, 1 => 1
  edges :=
    { ⟨Sum.inl 0, 0,
        fun x ↦ if x = 0 then ⟨-4, -2, by norm_num⟩ else RatInterval.singleton 0,
        fun _ ↦ some 0,
        Sum.inr 0⟩,
      ⟨Sum.inr 0, 0,
        fun x ↦ if x = 0 then ⟨0, 3, by norm_num⟩ else ⟨0, 2, by norm_num⟩,
        fun x ↦ if x = 0 then some 1 else none,
        Sum.inl 1⟩,
      ⟨Sum.inl 1, 1,
        fun x ↦ if x = 0 then RatInterval.singleton 1 else ⟨0, 4, by norm_num⟩,
        fun _ ↦ some 0,
        Sum.inl 0⟩ }
  edges_finite := (Set.finite_singleton _).union ((Set.finite_singleton _).union
    (Set.finite_singleton _))
  initialized := by
    intro e he x hne
    rcases he with rfl | rfl | rfl
    · simp
    · match x with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => exact (hne rfl).elim
    · simp

/-- `nontrivialGame` is syntactically edge-deterministic. -/
public theorem nontrivialGame_edgeDeterministic : nontrivialGame.EdgeDeterministic := by
  rw [InitializedSingularGame.edgeDeterministic_iff]
  rintro e₁ he₁ e₂ he₂ hsrc hact _
  rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · exact ⟨rfl, rfl⟩
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · exact ⟨rfl, rfl⟩

/-- Concrete Player 1 strategy on `nontrivialGame`: at `Sum.inl 0` wait `1` time unit and play
action `0`; at `Sum.inl 1` wait `0` time units and play action `1`. -/
public def nontrivialStrategy :
    InitializedSingularGame.Strategy (Fin 2) (Fin 1) (Fin 2) (Fin 2) :=
  fun hs ↦
    match hs.getLast? with
    | some (Sum.inl 0, _) => (0, 1)
    | _ => (1, 0)

/-- State invariant satisfied at every configuration reachable in `nontrivialGame`:
- at `Sum.inl 0`, `v = (0, 0)`,
- at `Sum.inr 0`, `v = (0, 0)`,
- at `Sum.inl 1`, `v 0 = 1` and `0 ≤ v 1 ≤ 2`. -/
private def nontrivialReachInv (q : Config (Fin 2) (Fin 1) (Fin 2)) : Prop :=
  match q.1 with
  | Sum.inl 0 => q.2 0 = 0 ∧ q.2 1 = 0
  | Sum.inr 0 => q.2 0 = 0 ∧ q.2 1 = 0
  | Sum.inl 1 => q.2 0 = 1 ∧ 0 ≤ q.2 1 ∧ q.2 1 ≤ 2

private lemma nontrivialReachInv_step {q q' : Config (Fin 2) (Fin 1) (Fin 2)} {m : Move (Fin 2)}
    (htr : nontrivialGame.lts.Tr q m q') :
    nontrivialReachInv q' := by
  rcases nontrivialGame.lts_tr_iff.mp htr with ⟨e, hstep⟩
  rcases (nontrivialGame.stepWithEdge_iff).mp hstep with ⟨he, hsrc, _, hdst, hgrd, hv'⟩
  rcases he with rfl | rfl | rfl
  · -- Edge 1: `Sum.inl 0 → Sum.inr 0`, resets both variables to `0`.
    have hq'1 : q'.1 = Sum.inr 0 := hdst.symm
    have hv0 : q'.2 0 = 0 := by
      have h := congrFun hv' 0
      dsimp only at h
      rw [resetApply_some (rst := fun _ ↦ some 0) (q := 0) rfl] at h
      simpa using h
    have hv1 : q'.2 1 = 0 := by
      have h := congrFun hv' 1
      dsimp only at h
      rw [resetApply_some (rst := fun _ ↦ some 0) (q := 0) rfl] at h
      simpa using h
    simp only [nontrivialReachInv, hq'1]
    exact ⟨hv0, hv1⟩
  · -- Edge 2: `Sum.inr 0 → Sum.inl 1`, resets `x₀ := 1` and keeps `x₁ = v 1 + t ∈ [0, 2]`.
    have hq1 : q.1 = Sum.inr 0 := hsrc.symm
    have hq'1 : q'.1 = Sum.inl 1 := hdst.symm
    have hgrd1 := hgrd 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [InitializedSingularGame.delayVal_apply] at hgrd1
    simp only [hq1, nontrivialGame, h10, ↓reduceIte, RatInterval.mem_toSet_iff] at hgrd1
    have hv0 : q'.2 0 = 1 := by
      have h := congrFun hv' 0
      dsimp only at h
      rw [resetApply_some (q := 1) (by simp)] at h
      simpa using h
    have hv1 : q'.2 1 = q.2 1 + (m.2 : ℝ) * ((1 : ℚ) : ℝ) := by
      have h := congrFun hv' 1
      dsimp only at h
      rw [resetApply_none (by simp [h10]), InitializedSingularGame.delayVal_apply] at h
      simpa [hq1, nontrivialGame] using h
    simp only [nontrivialReachInv, hq'1]
    refine ⟨hv0, ?_, ?_⟩
    · rw [hv1]; simpa using hgrd1.1
    · rw [hv1]; simpa using hgrd1.2
  · -- Edge 3: `Sum.inl 1 → Sum.inl 0`, resets both variables to `0`.
    have hq'1 : q'.1 = Sum.inl 0 := hdst.symm
    have hv0 : q'.2 0 = 0 := by
      have h := congrFun hv' 0
      dsimp only at h
      rw [resetApply_some (rst := fun _ ↦ some 0) (q := 0) rfl] at h
      simpa using h
    have hv1 : q'.2 1 = 0 := by
      have h := congrFun hv' 1
      dsimp only at h
      rw [resetApply_some (rst := fun _ ↦ some 0) (q := 0) rfl] at h
      simpa using h
    simp only [nontrivialReachInv, hq'1]
    exact ⟨hv0, hv1⟩

private lemma nontrivialReachInv_of_execution {ms : List (Move (Fin 2))}
    {q : Config (Fin 2) (Fin 1) (Fin 2)} {hs : List (Config (Fin 2) (Fin 1) (Fin 2))}
    (hexec : nontrivialGame.lts.Execution nontrivialGame.initConfig ms q hs) :
    nontrivialReachInv q := by
  have hinit : nontrivialReachInv nontrivialGame.initConfig := by
    simp [nontrivialReachInv, nontrivialGame]
  suffices ∀ s, nontrivialReachInv s →
      ∀ {ms q hs}, nontrivialGame.lts.Execution s ms q hs → nontrivialReachInv q from
    this nontrivialGame.initConfig hinit hexec
  intro s hs_inv ms q hs hex
  induction hex with
  | refl => exact hs_inv
  | stepL htr _ ih => exact ih (nontrivialReachInv_step htr)

/-- `nontrivialStrategy` is an admissible Player 1 strategy on `nontrivialGame`. -/
public theorem nontrivialStrategy_admissible :
    nontrivialGame.IsAdmissibleP1Strategy nontrivialStrategy := by
  rw [InitializedSingularGame.isAdmissibleP1Strategy_iff]
  intro hs hcons hne hlastP1
  rcases nontrivialGame.isP1ConsistentHistory_iff.mp hcons with ⟨ms, q, hexec, _⟩
  have hq : hs.getLast hne = q := hexec.getLast
  have hinv : nontrivialReachInv (hs.getLast hne) := hq ▸ nontrivialReachInv_of_execution hexec
  have hlast? : hs.getLast? = some (hs.getLast hne) := List.getLast?_eq_some_getLast hne
  rcases hgl : hs.getLast hne with ⟨loc, val⟩
  rw [hgl] at hlastP1 hinv hlast?
  cases loc with
  | inr l₂ =>
    exact (InitializedSingularGame.not_isPlayerOne_inr l₂ val hlastP1).elim
  | inl l₁ =>
    have hl₁ : l₁ = 0 ∨ l₁ = 1 := by omega
    rcases hl₁ with rfl | rfl
    · have hmove : nontrivialStrategy hs = (0, 1) := by
        simp [nontrivialStrategy, hlast?]
      rw [hmove]
      simp only [nontrivialReachInv] at hinv
      rcases hinv with ⟨h0, h1⟩
      let e₁ : HybridEdge (Fin 2 ⊕ Fin 1) (Fin 2) (Fin 2) :=
        ⟨Sum.inl 0, 0,
          fun x ↦ if x = 0 then ⟨-4, -2, by norm_num⟩ else RatInterval.singleton 0,
          fun _ ↦ some 0, Sum.inr 0⟩
      refine ⟨(Sum.inr 0, resetApply e₁.rst (nontrivialGame.delayVal (Sum.inl 0) val 1)),
        nontrivialGame.lts_tr_iff.mpr ⟨e₁, (nontrivialGame.stepWithEdge_iff).mpr ?_⟩⟩
      refine ⟨Or.inl rfl, rfl, rfl, rfl, ?_, rfl⟩
      intro x
      have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl
      · rw [InitializedSingularGame.delayVal_apply]
        simp only [h0, nontrivialGame, e₁, ↓reduceIte, RatInterval.mem_toSet_iff]
        norm_num
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [InitializedSingularGame.delayVal_apply]
        simp only [h1, nontrivialGame, e₁, h10, ↓reduceIte, RatInterval.mem_singleton_iff]
        norm_num
    · have hmove : nontrivialStrategy hs = (1, 0) := by
        simp [nontrivialStrategy, hlast?]
      rw [hmove]
      simp only [nontrivialReachInv] at hinv
      rcases hinv with ⟨h0, h1a, h1b⟩
      let e₃ : HybridEdge (Fin 2 ⊕ Fin 1) (Fin 2) (Fin 2) :=
        ⟨Sum.inl 1, 1,
          fun x ↦ if x = 0 then RatInterval.singleton 1 else ⟨0, 4, by norm_num⟩,
          fun _ ↦ some 0, Sum.inl 0⟩
      refine ⟨(Sum.inl 0, resetApply e₃.rst (nontrivialGame.delayVal (Sum.inl 1) val 0)),
        nontrivialGame.lts_tr_iff.mpr ⟨e₃, (nontrivialGame.stepWithEdge_iff).mpr ?_⟩⟩
      refine ⟨Or.inr (Or.inr rfl), rfl, rfl, rfl, ?_, rfl⟩
      intro x
      have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl
      · rw [InitializedSingularGame.delayVal_apply]
        simp only [h0, nontrivialGame, e₃, ↓reduceIte, RatInterval.mem_singleton_iff]
        norm_num
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [InitializedSingularGame.delayVal_apply]
        simp only [nontrivialGame, e₃, h10, ↓reduceIte, RatInterval.mem_toSet_iff,
          NNReal.coe_zero, zero_mul, add_zero]
        exact ⟨by simpa using h1a, by norm_num; linarith⟩

/-- **Unconditional Joint Non-Vacuity Witness**:
all hypotheses of `singular_bisimilar_timed` and `synthesis_equivalence` are jointly inhabited on
the non-degenerate 2-player, 2-variable game `nontrivialGame`, yielding an admissible Player 1
strategy in the finite-location timed turn-based game `singularToTimed nontrivialGame` that
preserves the trace property `P` (starting at observation `0`). -/
public theorem nontrivialGame_joint_witness :
    (singularToTimed nontrivialGame).IsTimedGame ∧
    Bisimilar nontrivialGame (singularToTimed nontrivialGame) ∧
    ∃ σ₁' : InitializedSingularGame.Strategy
        (TimedLoc₁ nontrivialGame) (TimedLoc₂ nontrivialGame) (Fin 2) (Fin 2),
      (singularToTimed nontrivialGame).IsAdmissibleP1Strategy σ₁' ∧
      (singularToTimed nontrivialGame).SatisfiesProperty σ₁' {t | t 0 = 0} := by
  have hsat : nontrivialGame.SatisfiesProperty nontrivialStrategy {t | t 0 = 0} := by
    rw [InitializedSingularGame.satisfiesProperty_iff]
    intro t ht
    rcases nontrivialGame.mem_outcomeTraces_iff.mp ht with ⟨ρ, _, rfl⟩
    change ρ.trace 0 = 0
    rw [InitializedSingularGame.InfiniteRun.trace_apply, ρ.init_eq]
    rfl
  refine ⟨singularToTimed_isTimedGame nontrivialGame,
    singular_bisimilar_timed nontrivialGame, ?_⟩
  exact (synthesis_equivalence nontrivialGame_edgeDeterministic {t | t 0 = 0}).mp
    ⟨nontrivialStrategy, nontrivialStrategy_admissible, hsat⟩

end NonVacuityWitness

end Papers.arxiv_2409_05498
