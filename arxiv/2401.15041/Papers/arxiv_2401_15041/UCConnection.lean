module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Künnemann, Marco Patrignani, Ethan
   Cecchetti, "Computationally Bounded Robust Compilation and Universally Composable Security",
   arXiv:2401.15041v1, https://arxiv.org/abs/2401.15041, DOI:
   https://doi.org/10.1109/CSF61375.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2401_15041.ComputationalRC
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Connecting Universally Composable Security and Robust Compilation

Formalizes Sections 2.1, 3.4, 4.1, and 5 of Künnemann, Patrignani, and Cecchetti,
*Computationally Bounded Robust Compilation and Universally Composable Security*
(`arXiv:2401.15041v1`):

* Definition 1 (`def:perf-uc`): Perfect UC Emulation (`PerfUC`).
* Definition 3 (`def:comp-uc`): Computational UC Emulation (`CompUC`), together with its exact
  equivalence to `Cslib.Crypto.Game.Indistinguishable`.
* Section 4.1 (`main.tex:906-914`): Statistical UC Emulation (`StatUC`).
* Axioms 1, 2, and 4 (`ax:uc-rc`, `ax:canon-env`, `ax:final-bit`) packaged in `UCRCSemantics`,
  and Axiom 3 (`ax:nonprob-complete`) packaged in `UCRCSemantics.NonProbEnvCompleteComp` (with
  its perfect and statistical counterparts `NonProbEnvCompletePerf`, `NonProbEnvCompleteStat`).
* The core semantic bridge: for every non-probabilistic environment `Z`, the restricted trace
  weight `traceBitWeight` of `Behav(A ⋈ π)` equals `Exec_n(Z, A, π)`.
* Lemma 2 (`lem:emul-is-uc`, `main.tex:1029-1034`): both computational and perfect UC emulation
  coincide with emulation-set membership (plus the statistical UC counterpart).
* Theorem 2 (`thm:compRHCeqUC`, `main.tex:746-749`, Figure 1b, Isabelle `compRHCeqUC`):
  `CRHC ↔ ∀ P, CompUC (comp P) P`, together with the recovered perfect (`RHC ↔ ∀ P, PerfUC`)
  and statistical (`PRHC(≅, True, True) ↔ ∀ P, StatUC`) correspondences.
-/

public section

namespace Papers.arxiv_2401_15041

open Cslib.Crypto
open scoped ENNReal NNReal

section UCDefs

variable {SrcProg SrcCtx SrcWhole TrgProg TrgCtx TrgWhole Env : Type*}

/-- **Definition 1** (`def:perf-uc`, `main.tex:426-430`): Protocol `π` *perfectly UC-emulates*
functionality `F` (`π ⊢_UC^= F`) if for every adversary `A` there is a simulator `S` such that
every environment `Z` produces identical output distributions at every security parameter. -/
def PerfUC (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) : Prop :=
  ∀ A, ∃ S, ∀ Z, (fun n ↦ execT n Z A π) = (fun n ↦ execS n Z S F)

/-- Semantic characterization of `PerfUC`. -/
theorem perfUC_iff (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) :
    PerfUC execS execT π F ↔
      ∀ A, ∃ S, ∀ Z, (fun n ↦ execT n Z A π) = (fun n ↦ execS n Z S F) :=
  Iff.rfl

/-- **Definition 3** (`def:comp-uc`, `main.tex:457-461`, `main.tex:589-594`,
`main.tex:1345-1347`): Protocol `π` *computationally UC-emulates* functionality `F`
(`π ⊢_UC^≈ F`) if for every adversary `A` such that `A ⋈_T π` is polynomial-time, there is a
simulator `S` such that `S ⋈_S F` is polynomial-time and every PPT environment `Z` produces
indistinguishable output ensembles `Exec(Z, A, π) ≈ Exec(Z, S, F)`. -/
def CompUC (linkS : SrcCtx → SrcProg → SrcWhole) (linkT : TrgCtx → TrgProg → TrgWhole)
    (polyS : SrcWhole → Prop) (polyT : TrgWhole → Prop) (isPPT : Env → Prop)
    (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) : Prop :=
  ∀ A, polyT (linkT A π) →
    ∃ S, polyS (linkS S F) ∧
      ∀ Z, isPPT Z → EnsembleIndist (fun n ↦ execT n Z A π) (fun n ↦ execS n Z S F)

/-- Semantic characterization of `CompUC`. -/
theorem compUC_iff
    (linkS : SrcCtx → SrcProg → SrcWhole) (linkT : TrgCtx → TrgProg → TrgWhole)
    (polyS : SrcWhole → Prop) (polyT : TrgWhole → Prop) (isPPT : Env → Prop)
    (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) :
    CompUC linkS linkT polyS polyT isPPT execS execT π F ↔
      ∀ A, polyT (linkT A π) →
        ∃ S, polyS (linkS S F) ∧
          ∀ Z, isPPT Z → EnsembleIndist (fun n ↦ execT n Z A π) (fun n ↦ execS n Z S F) :=
  Iff.rfl

/-- Computational UC emulation expressed directly via `Cslib.Crypto.Game.Indistinguishable`. -/
theorem compUC_iff_gameIndistinguishable
    (linkS : SrcCtx → SrcProg → SrcWhole) (linkT : TrgCtx → TrgProg → TrgWhole)
    (polyS : SrcWhole → Prop) (polyT : TrgWhole → Prop) (isPPT : Env → Prop)
    (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) :
    CompUC linkS linkT polyS polyT isPPT execS execT π F ↔
      ∀ A, polyT (linkT A π) →
        ∃ S, polyS (linkS S F) ∧
          Game.Indistinguishable (fun Z n ↦ execT n Z A π) (fun Z n ↦ execS n Z S F) isPPT := by
  simp only [CompUC, forall_ensembleIndist_iff_gameIndistinguishable]

/-- **Section 4.1** (`main.tex:906-914`): Protocol `π` *statistically UC-emulates* functionality
`F` if for every adversary `A` there is a simulator `S` such that every (unbounded) environment
`Z` produces indistinguishable output ensembles `Exec(Z, A, π) ≈ Exec(Z, S, F)`. -/
def StatUC (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) : Prop :=
  ∀ A, ∃ S, ∀ Z, EnsembleIndist (fun n ↦ execT n Z A π) (fun n ↦ execS n Z S F)

/-- Semantic characterization of `StatUC`. -/
theorem statUC_iff (execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game)
    (execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game)
    (π : TrgProg) (F : SrcProg) :
    StatUC execS execT π F ↔
      ∀ A, ∃ S, ∀ Z, EnsembleIndist (fun n ↦ execT n Z A π) (fun n ↦ execS n Z S F) :=
  Iff.rfl

end UCDefs

/-- Joint UC and RC execution semantics satisfying **Axiom 1** (`ax:uc-rc`, `main.tex:702-707`),
**Axiom 2** (`ax:canon-env`, `main.tex:711-716`), and **Axiom 4** (`ax:final-bit`,
`main.tex:738-743`). Axiom 3 (`ax:nonprob-complete`) is kept as a separate predicate so each
theorem records its exact minimal hypotheses. -/
structure UCRCSemantics (SrcProg SrcCtx SrcWhole TrgProg TrgCtx TrgWhole Act Env : Type*) where
  /-- Source language linking and trace semantics. -/
  srcSem : TraceSemantics SrcProg SrcCtx SrcWhole (ParamTrace Act)
  /-- Target language linking and trace semantics. -/
  trgSem : TraceSemantics TrgProg TrgCtx TrgWhole (ParamTrace Act)
  /-- Polynomial-time environments (`PPT`). -/
  pptEnvs : Set Env
  /-- Non-probabilistic (deterministic) environments. -/
  nonProbEnvs : Set Env
  /-- Polynomial-time source whole programs (`poly_S`). -/
  polySrc : Set SrcWhole
  /-- Polynomial-time target whole programs (`poly_T`). -/
  polyTrg : Set TrgWhole
  /-- Binary output distribution `Exec_n(Z, S, F)` for source executions. -/
  execS : ℕ → Env → SrcCtx → SrcProg → Cslib.Crypto.Game
  /-- Binary output distribution `Exec_n(Z, A, π)` for target executions. -/
  execT : ℕ → Env → TrgCtx → TrgProg → Cslib.Crypto.Game
  /-- Finite-trace distribution `ExecT_n(Z, S, F)` for source executions. -/
  execTS : ℕ → Env → SrcCtx → SrcProg → PMF (List Act)
  /-- Finite-trace distribution `ExecT_n(Z, A, π)` for target executions. -/
  execTT : ℕ → Env → TrgCtx → TrgProg → PMF (List Act)
  /-- Canonical environment `z(m)` associated to a trace prefix `m` (`main.tex:699-700`). -/
  canonEnv : ParamTrace Act → Env
  /-- Final-bit extraction function `β : List Act → Option Bool` (`main.tex:736`). -/
  finalBit : List Act → Option Bool
  /-- **Axiom 1** (`ax:uc-rc`, target language): `A ⋈ π ⇝ (μ, ρ, n)` iff
  `Pr[ExecT_n(z(m), A, π) = μ] = ρ > 0`. -/
  ax_uc_rc_trg : ∀ A π m,
    (trgSem.link A π, m) ∈ trgSem.sem ↔
      execTT m.secParam (canonEnv m) A π m.actions = (m.prob : ℝ≥0∞) ∧ 0 < m.prob
  /-- **Axiom 1** (`ax:uc-rc`, source language): `S ⋈ F ⇝ (μ, ρ, n)` iff
  `Pr[ExecT_n(z(m), S, F) = μ] = ρ > 0`. -/
  ax_uc_rc_src : ∀ S F m,
    (srcSem.link S F, m) ∈ srcSem.sem ↔
      execTS m.secParam (canonEnv m) S F m.actions = (m.prob : ℝ≥0∞) ∧ 0 < m.prob
  /-- **Axiom 2** (`ax:canon-env`, target language): for any non-probabilistic environment `Z`
  consistent with `μ` at security parameter `n`, `ExecT_n(Z, A, π)` agrees with
  `ExecT_n(z(m), A, π)` on `μ`. -/
  ax_canon_env_trg : ∀ Z m, Z ∈ nonProbEnvs →
    ((∃ A' π', 0 < execTT m.secParam Z A' π' m.actions) ∨
      (∃ S' F', 0 < execTS m.secParam Z S' F' m.actions)) →
    ∀ A π, execTT m.secParam Z A π m.actions = execTT m.secParam (canonEnv m) A π m.actions
  /-- **Axiom 2** (`ax:canon-env`, source language): for any non-probabilistic environment `Z`
  consistent with `μ` at security parameter `n`, `ExecT_n(Z, S, F)` agrees with
  `ExecT_n(z(m), S, F)` on `μ`. -/
  ax_canon_env_src : ∀ Z m, Z ∈ nonProbEnvs →
    ((∃ A' π', 0 < execTT m.secParam Z A' π' m.actions) ∨
      (∃ S' F', 0 < execTS m.secParam Z S' F' m.actions)) →
    ∀ S F, execTS m.secParam Z S F m.actions = execTS m.secParam (canonEnv m) S F m.actions
  /-- **Axiom 4** (`ax:final-bit`, target language):
  `Pr[Exec_n(Z, A, π) = b] = ∑_{β(μ) = b} Pr[ExecT_n(Z, A, π) = μ]`. -/
  ax_final_bit_trg : ∀ n Z A π b,
    execT n Z A π b = ∑' μ : { μ : List Act // finalBit μ = some b }, execTT n Z A π μ.1
  /-- **Axiom 4** (`ax:final-bit`, source language):
  `Pr[Exec_n(Z, S, F) = b] = ∑_{β(μ) = b} Pr[ExecT_n(Z, S, F) = μ]`. -/
  ax_final_bit_src : ∀ n Z S F b,
    execS n Z S F b = ∑' μ : { μ : List Act // finalBit μ = some b }, execTS n Z S F μ.1

namespace UCRCSemantics

variable {SrcProg SrcCtx SrcWhole TrgProg TrgCtx TrgWhole Act Env : Type*}
variable (B : UCRCSemantics SrcProg SrcCtx SrcWhole TrgProg TrgCtx TrgWhole Act Env)

/-- A finite action sequence `μ` is *consistent* with environment `Z` at security parameter `n`
if some (target or source) execution with `Z` produces `μ` with positive probability
(`main.tex:515`, `main.tex:713`). -/
def consistent (Z : Env) (n : ℕ) (μ : List Act) : Prop :=
  (∃ A' π', 0 < B.execTT n Z A' π' μ) ∨ (∃ S' F', 0 < B.execTS n Z S' F' μ)

/-- Semantic characterization of `UCRCSemantics.consistent`. -/
theorem consistent_iff (Z : Env) (n : ℕ) (μ : List Act) :
    B.consistent Z n μ ↔
      (∃ A' π', 0 < B.execTT n Z A' π' μ) ∨ (∃ S' F', 0 < B.execTS n Z S' F' μ) :=
  Iff.rfl

/-- Computational indistinguishability `≊` instantiated on `B`. -/
def compIndRel : Set (ParamTrace Act) → Set (ParamTrace Act) → Prop :=
  compInd B.consistent B.finalBit (· ∈ B.pptEnvs) (· ∈ B.nonProbEnvs)

/-- Statistical indistinguishability `≅` instantiated on `B`. -/
def statIndRel : Set (ParamTrace Act) → Set (ParamTrace Act) → Prop :=
  statInd B.consistent B.finalBit (· ∈ B.nonProbEnvs)

/-- **Axiom 3** (`ax:nonprob-complete`, `main.tex:722-726`): Non-Probabilistic Environment
Completeness in the computational setting. -/
def NonProbEnvCompleteComp : Prop :=
  ∀ A π S F Z, Z ∈ B.pptEnvs →
    ¬ EnsembleIndist (fun n ↦ B.execT n Z A π) (fun n ↦ B.execS n Z S F) →
    ∃ Z', Z' ∈ B.nonProbEnvs ∧ Z' ∈ B.pptEnvs ∧
      ¬ EnsembleIndist (fun n ↦ B.execT n Z' A π) (fun n ↦ B.execS n Z' S F)

/-- Semantic characterization of `NonProbEnvCompleteComp`. -/
theorem nonProbEnvCompleteComp_iff :
    B.NonProbEnvCompleteComp ↔
      ∀ A π S F Z, Z ∈ B.pptEnvs →
        ¬ EnsembleIndist (fun n ↦ B.execT n Z A π) (fun n ↦ B.execS n Z S F) →
        ∃ Z', Z' ∈ B.nonProbEnvs ∧ Z' ∈ B.pptEnvs ∧
          ¬ EnsembleIndist (fun n ↦ B.execT n Z' A π) (fun n ↦ B.execS n Z' S F) :=
  Iff.rfl

/-- Perfect version of **Axiom 3** (`main.tex:727-728`, from Patrignani–Künnemann–Cecchetti
2022): any distinguishing environment implies a non-probabilistic distinguishing environment. -/
def NonProbEnvCompletePerf : Prop :=
  ∀ A π S F Z,
    (fun n ↦ B.execT n Z A π) ≠ (fun n ↦ B.execS n Z S F) →
    ∃ Z', Z' ∈ B.nonProbEnvs ∧ (fun n ↦ B.execT n Z' A π) ≠ (fun n ↦ B.execS n Z' S F)

/-- Semantic characterization of `NonProbEnvCompletePerf`. -/
theorem nonProbEnvCompletePerf_iff :
    B.NonProbEnvCompletePerf ↔
      ∀ A π S F Z,
        (fun n ↦ B.execT n Z A π) ≠ (fun n ↦ B.execS n Z S F) →
        ∃ Z', Z' ∈ B.nonProbEnvs ∧ (fun n ↦ B.execT n Z' A π) ≠ (fun n ↦ B.execS n Z' S F) :=
  Iff.rfl

/-- Statistical (unbounded-environment) version of **Axiom 3** (`main.tex:906-914`). -/
def NonProbEnvCompleteStat : Prop :=
  ∀ A π S F Z,
    ¬ EnsembleIndist (fun n ↦ B.execT n Z A π) (fun n ↦ B.execS n Z S F) →
    ∃ Z', Z' ∈ B.nonProbEnvs ∧
      ¬ EnsembleIndist (fun n ↦ B.execT n Z' A π) (fun n ↦ B.execS n Z' S F)

/-- Semantic characterization of `NonProbEnvCompleteStat`. -/
theorem nonProbEnvCompleteStat_iff :
    B.NonProbEnvCompleteStat ↔
      ∀ A π S F Z,
        ¬ EnsembleIndist (fun n ↦ B.execT n Z A π) (fun n ↦ B.execS n Z S F) →
        ∃ Z', Z' ∈ B.nonProbEnvs ∧
          ¬ EnsembleIndist (fun n ↦ B.execT n Z' A π) (fun n ↦ B.execS n Z' S F) :=
  Iff.rfl

/-- Defining halting property of the canonical environment `z(m)` (`main.tex:699-700`): for each
trace `m = (μ, ρ, n)`, there is a final bit `b` that `z(m)` outputs with exact probability
`Pr[ExecT_n(z(m), ·) = μ]`. Needed solely for the `PerfUC → Emul_{=,True,True}` direction of
Lemma 2 (not used in Theorem 2 `compRHCeqUC`). -/
def CanonEnvHalts : Prop :=
  ∀ m : ParamTrace Act, ∃ b : Bool,
    (∀ A π, B.execT m.secParam (B.canonEnv m) A π b =
      B.execTT m.secParam (B.canonEnv m) A π m.actions) ∧
    (∀ S F, B.execS m.secParam (B.canonEnv m) S F b =
      B.execTS m.secParam (B.canonEnv m) S F m.actions)

/-- Semantic characterization of `CanonEnvHalts`. -/
theorem canonEnvHalts_iff :
    B.CanonEnvHalts ↔
      ∀ m : ParamTrace Act, ∃ b : Bool,
        (∀ A π, B.execT m.secParam (B.canonEnv m) A π b =
          B.execTT m.secParam (B.canonEnv m) A π m.actions) ∧
        (∀ S F, B.execS m.secParam (B.canonEnv m) S F b =
          B.execTS m.secParam (B.canonEnv m) S F m.actions) :=
  Iff.rfl

private theorem traceBitWeight_eq_exec_of_axioms
    {Act Env : Type*}
    {consistent : Env → ℕ → List Act → Prop}
    {finalBit : List Act → Option Bool}
    {T : Set (ParamTrace Act)} {Z : Env} {n : ℕ} {b : Bool}
    {execOut : Cslib.Crypto.Game} {execTrace : PMF (List Act)}
    (hfinal : execOut b = ∑' μ : { μ : List Act // finalBit μ = some b }, execTrace μ.1)
    (hpos_cons : ∀ μ, 0 < execTrace μ → consistent Z n μ)
    (hmem : ∀ (μ : List Act) (ρ : ℝ≥0), consistent Z n μ →
      ((⟨μ, ρ, n⟩ : ParamTrace Act) ∈ T ↔ execTrace μ = (ρ : ℝ≥0∞) ∧ 0 < ρ)) :
    traceBitWeight consistent finalBit T Z n b = execOut b := by
  rw [traceBitWeight_eq_tsum, hfinal]
  let S₁ := { p : List Act × ℝ≥0 //
      (⟨p.1, p.2, n⟩ : ParamTrace Act) ∈ T ∧ consistent Z n p.1 ∧ finalBit p.1 = some b }
  let S₂ := { μ : List Act // finalBit μ = some b ∧ execTrace μ ≠ 0 }
  let e : S₁ ≃ S₂ :=
    { toFun := fun x ↦
        ⟨x.1.1, x.2.2.2, by
          have ⟨heq, hpos⟩ := (hmem x.1.1 x.1.2 x.2.2.1).mp x.2.1
          rw [heq]
          exact ENNReal.coe_ne_zero.mpr hpos.ne'⟩
      invFun := fun y ↦
        let ρ : ℝ≥0 := (execTrace y.1).toNNReal
        have hcons : consistent Z n y.1 := hpos_cons y.1 (pos_iff_ne_zero.mpr y.2.2)
        have htop : execTrace y.1 ≠ ⊤ := PMF.apply_ne_top _ _
        have hcoe : (ρ : ℝ≥0∞) = execTrace y.1 := ENNReal.coe_toNNReal htop
        have hpos : 0 < ρ := by
          rw [pos_iff_ne_zero]
          intro h0
          apply y.2.2
          rw [← hcoe, h0, ENNReal.coe_zero]
        ⟨⟨y.1, ρ⟩, (hmem y.1 ρ hcons).mpr ⟨hcoe.symm, hpos⟩, hcons, y.2.1⟩
      left_inv := fun x ↦ by
        have ⟨heq, _⟩ := (hmem x.1.1 x.1.2 x.2.2.1).mp x.2.1
        apply Subtype.ext
        exact Prod.ext rfl (by simp [heq])
      right_inv := fun y ↦ rfl }
  have hval : ∀ x : S₁, (x.1.2 : ℝ≥0∞) = execTrace (e x).1 := by
    rintro ⟨⟨μ, ρ⟩, hbeh, hcons, hfb⟩
    exact ((hmem μ ρ hcons).mp hbeh).1.symm
  calc ∑' x : S₁, (x.1.2 : ℝ≥0∞)
      = ∑' x : S₁, execTrace (e x).1 := tsum_congr hval
    _ = ∑' y : S₂, execTrace y.1 := e.tsum_eq (fun y ↦ execTrace y.1)
    _ = ∑' μ : { μ : List Act // finalBit μ = some b }, execTrace μ.1 :=
        (tsum_subtype_eq_tsum_support { μ : List Act | finalBit μ = some b }
          (fun μ ↦ execTrace μ)).symm

/-- Core semantic bridge for target programs: using Axioms 1, 2, and 4, restricting
`Behav(A ⋈ π)` to any non-probabilistic environment `Z` yields exact output probabilities
`Pr[Exec_n(Z, A, π) = b]`. -/
theorem traceBitWeight_behavT_eq_execT {Z : Env} (hnp : Z ∈ B.nonProbEnvs)
    (A : TrgCtx) (π : TrgProg) (n : ℕ) (b : Bool) :
    traceBitWeight B.consistent B.finalBit (B.trgSem.behav (B.trgSem.link A π)) Z n b =
      B.execT n Z A π b :=
  traceBitWeight_eq_exec_of_axioms
    (B.ax_final_bit_trg n Z A π b)
    (fun _ hpos ↦ Or.inl ⟨A, π, hpos⟩)
    (fun μ ρ hcons ↦ by
      rw [TraceSemantics.mem_behav, B.ax_uc_rc_trg,
        ← B.ax_canon_env_trg Z ⟨μ, ρ, n⟩ hnp hcons A π])

/-- Core semantic bridge for source programs: using Axioms 1, 2, and 4, restricting
`Behav(S ⋈ F)` to any non-probabilistic environment `Z` yields exact output probabilities
`Pr[Exec_n(Z, S, F) = b]`. -/
theorem traceBitWeight_behavS_eq_execS {Z : Env} (hnp : Z ∈ B.nonProbEnvs)
    (S : SrcCtx) (F : SrcProg) (n : ℕ) (b : Bool) :
    traceBitWeight B.consistent B.finalBit (B.srcSem.behav (B.srcSem.link S F)) Z n b =
      B.execS n Z S F b :=
  traceBitWeight_eq_exec_of_axioms
    (B.ax_final_bit_src n Z S F b)
    (fun _ hpos ↦ Or.inr ⟨S, F, hpos⟩)
    (fun μ ρ hcons ↦ by
      rw [TraceSemantics.mem_behav, B.ax_uc_rc_src,
        ← B.ax_canon_env_src Z ⟨μ, ρ, n⟩ hnp hcons S F])

/-- Computational indistinguishability of behaviors `Behav(A ⋈ π) ≊ Behav(S ⋈ F)` coincides
with computational UC indistinguishability over all PPT environments under Axioms 1–4. -/
theorem compInd_behav_iff_forall_ensembleIndist
    (hax3 : B.NonProbEnvCompleteComp) (A : TrgCtx) (π : TrgProg) (S : SrcCtx) (F : SrcProg) :
    B.compIndRel (B.trgSem.behav (B.trgSem.link A π)) (B.srcSem.behav (B.srcSem.link S F)) ↔
      ∀ Z, Z ∈ B.pptEnvs → EnsembleIndist (fun n ↦ B.execT n Z A π) (fun n ↦ B.execS n Z S F) := by
  rw [compIndRel, compInd_iff]
  constructor
  · intro hcomp Z hZ
    by_contra hnot
    obtain ⟨Z', hnp', hZ', hnot'⟩ := hax3 A π S F Z hZ hnot
    have hweight := hcomp Z' hZ' hnp'
    have hT : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.trgSem.behav (B.trgSem.link A π)) Z' n true) = (fun n ↦ B.execT n Z' A π true) :=
      funext fun n ↦ B.traceBitWeight_behavT_eq_execT hnp' A π n true
    have hS : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.srcSem.behav (B.srcSem.link S F)) Z' n true) = (fun n ↦ B.execS n Z' S F true) :=
      funext fun n ↦ B.traceBitWeight_behavS_eq_execS hnp' S F n true
    rw [hT, hS, weightIndist_of_game_iff] at hweight
    exact hnot' hweight
  · intro huc Z hZ hnp
    have hT : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.trgSem.behav (B.trgSem.link A π)) Z n true) = (fun n ↦ B.execT n Z A π true) :=
      funext fun n ↦ B.traceBitWeight_behavT_eq_execT hnp A π n true
    have hS : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.srcSem.behav (B.srcSem.link S F)) Z n true) = (fun n ↦ B.execS n Z S F true) :=
      funext fun n ↦ B.traceBitWeight_behavS_eq_execS hnp S F n true
    rw [hT, hS, weightIndist_of_game_iff]
    exact huc Z hZ

/-- **Lemma 2 (Computational)** (`lem:emul-is-uc`, `main.tex:1032`): Under Axioms 1–4,
computational UC emulation coincides with computational emulation-set membership
`π ⊢_UC^≈ F ↔ F ∈ Emul_{≊, poly_T, poly_S}(π)`. -/
theorem compUC_iff_mem_emulSet (hax3 : B.NonProbEnvCompleteComp)
    (π : TrgProg) (F : SrcProg) :
    CompUC B.srcSem.link B.trgSem.link (· ∈ B.polySrc) (· ∈ B.polyTrg) (· ∈ B.pptEnvs)
        B.execS B.execT π F ↔
      F ∈ emulSet B.trgSem B.srcSem B.compIndRel (· ∈ B.polyTrg) (· ∈ B.polySrc) π := by
  simp only [CompUC, mem_emulSet_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦
    exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  exact (B.compInd_behav_iff_forall_ensembleIndist hax3 A π S F).symm

/-- **Theorem 2** (`thm:compRHCeqUC`, `main.tex:746-749`, Figure 1b, Isabelle `compRHCeqUC`):
Under Axioms 1–4, a compiler satisfies `CRHC` if and only if every compiled program `comp P`
computationally UC-emulates its source program `P`. -/
theorem crhc_iff_forall_compUC (hax3 : B.NonProbEnvCompleteComp) (comp : SrcProg → TrgProg) :
    CRHC B.srcSem B.trgSem B.consistent B.finalBit (· ∈ B.pptEnvs) (· ∈ B.nonProbEnvs)
        (· ∈ B.polyTrg) (· ∈ B.polySrc) comp ↔
      ∀ P, CompUC B.srcSem.link B.trgSem.link (· ∈ B.polySrc) (· ∈ B.polyTrg) (· ∈ B.pptEnvs)
        B.execS B.execT (comp P) P := by
  rw [← prhc_compInd_iff_crhc, prhc_iff_forall_mem_emulSet]
  exact forall_congr' fun P ↦ (B.compUC_iff_mem_emulSet hax3 (comp P) P).symm

/-- Reverse direction of **Lemma 2 (Perfect)** (`lem:emul-is-uc`, `main.tex:1031`) using only
Axioms 1, 2, 4, and the perfect version of Axiom 3 (`NonProbEnvCompletePerf`), without needing
`CanonEnvHalts`. -/
theorem perfUC_of_mem_emulSet_eq (hax3p : B.NonProbEnvCompletePerf)
    {π : TrgProg} {F : SrcProg}
    (hmem : F ∈ emulSet B.trgSem B.srcSem Eq (fun _ ↦ True) (fun _ ↦ True) π) :
    PerfUC B.execS B.execT π F := by
  rw [mem_emulSet_iff] at hmem
  intro A
  obtain ⟨S, _, heq⟩ := hmem A trivial
  refine ⟨S, fun Z ↦ ?_⟩
  by_contra hne
  obtain ⟨Z', hnp', hne'⟩ := hax3p A π S F Z hne
  apply hne'
  funext n
  ext b
  rw [← B.traceBitWeight_behavT_eq_execT hnp' A π n b,
    ← B.traceBitWeight_behavS_eq_execS hnp' S F n b, heq]

/-- **Lemma 2 (Perfect)** (`lem:emul-is-uc`, `main.tex:1031`): Under Axioms 1, 2, 4, perfect
Axiom 3 (`NonProbEnvCompletePerf`), and the canonical-environment halting specification
(`CanonEnvHalts`, `main.tex:699-700`), perfect UC emulation coincides with
`Emul_{=, True, True}`. -/
theorem perfUC_iff_mem_emulSet_eq (hax3p : B.NonProbEnvCompletePerf)
    (hcanon : B.CanonEnvHalts) (π : TrgProg) (F : SrcProg) :
    PerfUC B.execS B.execT π F ↔
      F ∈ emulSet B.trgSem B.srcSem Eq (fun _ ↦ True) (fun _ ↦ True) π := by
  refine ⟨fun hperf ↦ (mem_emulSet_iff _ _ _ _ _).mpr fun A _ ↦ ?_,
    B.perfUC_of_mem_emulSet_eq hax3p⟩
  obtain ⟨S, hS⟩ := hperf A
  refine ⟨S, trivial, ?_⟩
  ext m
  rw [TraceSemantics.mem_behav, TraceSemantics.mem_behav, B.ax_uc_rc_trg, B.ax_uc_rc_src]
  obtain ⟨b, hT, hS'⟩ := hcanon m
  have heq_exec : B.execT m.secParam (B.canonEnv m) A π b =
      B.execS m.secParam (B.canonEnv m) S F b := by
    have hZ := congrFun (hS (B.canonEnv m)) m.secParam
    exact congrArg (fun g : Cslib.Crypto.Game ↦ g b) hZ
  have htrace : B.execTT m.secParam (B.canonEnv m) A π m.actions =
      B.execTS m.secParam (B.canonEnv m) S F m.actions := by
    rw [← hT A π, ← hS' S F, heq_exec]
  rw [htrace]

/-- **Sections 2.3, 4.1, and 5** (`main.tex:492`, `main.tex:898-899`, `main.tex:1036-1037`):
Recovery of the perfect UC–RHC correspondence of Patrignani, Künnemann, and Cecchetti (2022)
via Proposition 1, Lemma 1, and Lemma 2. -/
theorem rhc_iff_forall_perfUC (hax3p : B.NonProbEnvCompletePerf)
    (hcanon : B.CanonEnvHalts) (comp : SrcProg → TrgProg) :
    RHC B.srcSem B.trgSem comp ↔ ∀ P, PerfUC B.execS B.execT (comp P) P := by
  rw [← prhc_eq_true_iff_rhc, prhc_iff_forall_mem_emulSet]
  exact forall_congr' fun P ↦ (B.perfUC_iff_mem_emulSet_eq hax3p hcanon (comp P) P).symm

/-- **Section 4.1** (`main.tex:906-914`): Statistical UC emulation coincides with
`Emul_{≅, True, True}` under Axioms 1, 2, 4, and unbounded Axiom 3 (`NonProbEnvCompleteStat`). -/
theorem statUC_iff_mem_emulSet (hax3s : B.NonProbEnvCompleteStat)
    (π : TrgProg) (F : SrcProg) :
    StatUC B.execS B.execT π F ↔
      F ∈ emulSet B.trgSem B.srcSem B.statIndRel (fun _ ↦ True) (fun _ ↦ True) π := by
  simp only [StatUC, mem_emulSet_iff, true_implies, true_and, statIndRel, statInd_iff]
  refine forall_congr' fun A ↦ exists_congr fun S ↦ ?_
  constructor
  · intro huc Z hnp
    have hT : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.trgSem.behav (B.trgSem.link A π)) Z n true) = (fun n ↦ B.execT n Z A π true) :=
      funext fun n ↦ B.traceBitWeight_behavT_eq_execT hnp A π n true
    have hS : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.srcSem.behav (B.srcSem.link S F)) Z n true) = (fun n ↦ B.execS n Z S F true) :=
      funext fun n ↦ B.traceBitWeight_behavS_eq_execS hnp S F n true
    rw [hT, hS, weightIndist_of_game_iff]
    exact huc Z
  · intro hstat Z
    by_contra hnot
    obtain ⟨Z', hnp', hnot'⟩ := hax3s A π S F Z hnot
    have hweight := hstat Z' hnp'
    have hT : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.trgSem.behav (B.trgSem.link A π)) Z' n true) = (fun n ↦ B.execT n Z' A π true) :=
      funext fun n ↦ B.traceBitWeight_behavT_eq_execT hnp' A π n true
    have hS : (fun n ↦ traceBitWeight B.consistent B.finalBit
        (B.srcSem.behav (B.srcSem.link S F)) Z' n true) = (fun n ↦ B.execS n Z' S F true) :=
      funext fun n ↦ B.traceBitWeight_behavS_eq_execS hnp' S F n true
    rw [hT, hS, weightIndist_of_game_iff] at hweight
    exact hnot' hweight

/-- **Section 4.1** (`main.tex:906-914`): `PRHC(≅, True, True)` coincides with Statistical UC
security. -/
theorem prhc_statInd_iff_forall_statUC (hax3s : B.NonProbEnvCompleteStat)
    (comp : SrcProg → TrgProg) :
    PRHC B.srcSem B.trgSem B.statIndRel (fun _ ↦ True) (fun _ ↦ True) comp ↔
      ∀ P, StatUC B.execS B.execT (comp P) P := by
  rw [prhc_iff_forall_mem_emulSet]
  exact forall_congr' fun P ↦ (B.statUC_iff_mem_emulSet hax3s (comp P) P).symm

end UCRCSemantics

end Papers.arxiv_2401_15041
