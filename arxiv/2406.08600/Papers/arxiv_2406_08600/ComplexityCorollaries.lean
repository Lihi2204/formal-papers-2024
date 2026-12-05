module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.ModP.Time
public import CslibFrontier.Computability.Complexity.Classes.Operators
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PP.Time
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.UP.Machine
public import Papers.arxiv_2406_08600.OnLocusUnion
public import Papers.arxiv_2406_08600.TuringBlum

import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Computability.Probabilistic.Sampling.Verifier
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Map
import PaperLib.Computability.Complexity.UnionTheorem
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.List

/-!
# Complexity-Class Corollaries: Corollary 2.2, Corollary 2.4, Defs 3.2 & 3.6, and Corollary A

Concrete Turing-machine and computational complexity theory instantiations of the refined
McCreight–Meyer Union Theorem from Matthew Fox and Chaitanya Karamchedu, *A Refinement of the
McCreight-Meyer Union Theorem* (`arXiv:2406.08600`):

1. **Definitions 3.2 & 3.6 and Table 1 on genuine multi-tape Turing-machine Blum measures**:
   `tmDTIME`/`tmP`, `tmDSPACE`/`tmPSPACE`, `tmSigmaTIME`/`tmSigmaP` (Definition 3.2),
   `tmPiTIME`/`tmPiP`, `tmBPTIME`/`tmBPP` (Definition 3.6), `tmNTIME`/`tmNP`, `tmCoNTIME`/`tmCoNP`,
   `tmPTIME`/`tmPP`, `tmRTIME`/`tmRP`, `tmCoRTIME`/`tmCoRP`, `tmUTIME`/`tmUP`, `tmCoUTIME`/`tmCoUP`,
   `tmParityTIME`/`tmParityP`, `tmCoParityTIME`/`tmCoParityP`, `tmModTIME`/`tmModP`, and
   `tmCoModTIME`/`tmCoModP` obtained directly by instantiating `blumLangClass`, `sigmaBlumClass`,
   `piBlumClass`, and `witnessBlumClass` on the genuine multi-tape Turing-machine Blum measures
   `tmTimeMeasure` and `tmSpaceMeasure`.
2. **Timed counterparts for upstream `Cslib.Complexity` classes**:
   `cslibRTIME`, `cslibUTIME`, `cslibSigmaTIME`, and `cslibPiTIME` together with their exact
   polynomial-union characterizations of `Cslib.Complexity.RP`, `Cslib.Complexity.UP`,
   `Cslib.Complexity.SigmaP`, and `Cslib.Complexity.PiP` (both operator-based and
   witness-independent, matching Definition 3.2).
3. **Simultaneous non-decreasing union theorem (`corollary_A`, `corollary_2_4`, `corollary_2_2`,
   and `corollary_A_tmBlum`)**: a *single* total computable, non-decreasing bound `t : ℕ → ℕ`
   dominating every polynomial `n^d` almost everywhere simultaneously satisfies all fifteen
   identities (i)--(xv) of **Corollary A** (`\label{cor:maincor}`, lines 501--521),
   **Corollary 2.4** (`\label{cor:intcorollary}`, lines 294--302), and **Corollary 2.2**
   (`\label{cor:intcorollary1}`, lines 266--274) for *both* the paper's Blum-operator multi-tape
   Turing-machine classes and the upstream `Cslib.Complexity` classes `P`/`DTIME`, `NP`/`NTIME`,
   `coNP`, `PP`/`PPTIME`, `BPP`/`BPTIME`, `BPP`/`BPOp`, `RP`/`cslibRTIME`, `coRP`,
   `UP`/`cslibUTIME`, `coUP`, `PSPACE`/`DSPACE`, `SharpP`/`SharpTIME`, `ParityP`/`ParityTIME`,
   `ParityP`/`ParityOp`, `ModP k`/`ModTIME k`, `coModP k`, `SigmaP k`/`cslibSigmaTIME k`,
   `PiP k`/`cslibPiTIME k`, and `AP`/`ATIME` over `encBits`, plus `corollary_A_nonvacuous`
   exhibiting a concrete non-degenerate binary language inside these classes.

## References

* Matthew Fox and Chaitanya Karamchedu, *A Refinement of the McCreight-Meyer Union Theorem*,
  Archive for Mathematical Logic (2026), `arXiv:2406.08600`,
  DOI `10.1007/s00153-026-01036-0`.
-/

public section

namespace Papers.arxiv_2406_08600

open Cslib Cslib.Complexity Cslib.Probability Filter PaperLib PaperLib.Computability
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped ENNReal

/-! ### Part 1: Paper's Turing-machine Blum complexity classes (Defs 3.2, 3.6, and Table 1) -/

noncomputable section

/-- Deterministic multi-tape TM Blum language class `DTIME(t) := L_{dtime}(t)`. -/
def tmDTIME (t : ℕ → ℕ) : Set (Set (List Bool)) := blumLangClass tmTimeMeasure t

/-- Deterministic polynomial-time Blum language class `P := ⋃_{d} DTIME(n^d)`. -/
def tmP : Set (Set (List Bool)) := ⋃ d : ℕ, tmDTIME (polyCollection d)

/-- Deterministic multi-tape TM Blum space class `DSPACE(t) := L_{dspace}(t)`. -/
def tmDSPACE (t : ℕ → ℕ) : Set (Set (List Bool)) := blumLangClass tmSpaceMeasure t

/-- Deterministic polynomial-space Blum language class `PSPACE := ⋃_{d} DSPACE(n^d)`. -/
def tmPSPACE : Set (Set (List Bool)) := ⋃ d : ℕ, tmDSPACE (polyCollection d)

/-- **Definition 3.2** (lines 337--346): the witness-independent alternating Turing-machine time
class `Σ_k TIME(t) := Σ_k L_{dtime}^{poly}(t)` on the genuine multi-tape TM Blum time measure
`tmTimeMeasure`. -/
def tmSigmaTIME (k : ℕ) (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  sigmaBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection k t

/-- Polynomial-hierarchy level `Σ_k^P := ⋃_{d} Σ_k TIME(n^d)` on `tmTimeMeasure`. -/
def tmSigmaP (k : ℕ) : Set (Set (List Bool)) := ⋃ d : ℕ, tmSigmaTIME k (polyCollection d)

/-- Complement alternating Turing-machine time class `Π_k TIME(t) := Π_k L_{dtime}^{poly}(t)`. -/
def tmPiTIME (k : ℕ) (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  piBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection k t

/-- Complement polynomial-hierarchy level `Π_k^P := ⋃_{d} Π_k TIME(n^d)` on `tmTimeMeasure`. -/
def tmPiP (k : ℕ) : Set (Set (List Bool)) := ⋃ d : ℕ, tmPiTIME k (polyCollection d)

/-- Witness-independent nondeterministic TM Blum class `NTIME(t)` (Table 1, criterion `(>, 0, =,
0)`). -/
def tmNTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection existsCriterion t

/-- Nondeterministic polynomial-time Blum class `NP := ⋃_{d} NTIME(n^d)`. -/
def tmNP : Set (Set (List Bool)) := ⋃ d : ℕ, tmNTIME (polyCollection d)

/-- Witness-independent co-nondeterministic TM Blum class `coNTIME(t)` (Table 1, criterion `(=, S,
<, S)`). -/
def tmCoNTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (forallCriterion Bool) t

/-- Co-nondeterministic polynomial-time Blum class `coNP := ⋃_{d} coNTIME(n^d)`. -/
def tmCoNP : Set (Set (List Bool)) := ⋃ d : ℕ, tmCoNTIME (polyCollection d)

/-- Unbounded-error probabilistic TM Blum class `PTIME(t)` (Table 1, criterion `(>, S/2, ≤,
S/2)`). -/
def tmPTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (ppCriterion Bool) t

/-- Unbounded-error probabilistic polynomial-time Blum class `PP := ⋃_{d} PTIME(n^d)`. -/
def tmPP : Set (Set (List Bool)) := ⋃ d : ℕ, tmPTIME (polyCollection d)

/-- **Definition 3.6** (lines 449--461): bounded-error probabilistic TM Blum class
`BPTIME(t) := W_{BP} L_{dtime}^{poly}(t)` (Table 1, exact threshold `≥ (2/3) 2^m` vs. `≤ (1/3)
2^m`). -/
def tmBPTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (bpCriterion Bool) t

/-- Bounded-error probabilistic polynomial-time Blum class `BPP := ⋃_{d} BPTIME(n^d)`. -/
def tmBPP : Set (Set (List Bool)) := ⋃ d : ℕ, tmBPTIME (polyCollection d)

/-- One-sided-error randomized TM Blum class `RTIME(t)` (Table 1, criterion `(≥, S/2, =, 0)`). -/
def tmRTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (rpCriterion Bool) t

/-- One-sided-error randomized polynomial-time Blum class `RP := ⋃_{d} RTIME(n^d)`. -/
def tmRP : Set (Set (List Bool)) := ⋃ d : ℕ, tmRTIME (polyCollection d)

/-- Complement randomized TM Blum class `coRTIME(t)` (Table 1, criterion `(=, S, ≤, S/2)`). -/
def tmCoRTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (coRpCriterion Bool) t

/-- Complement randomized polynomial-time Blum class `coRP := ⋃_{d} coRTIME(n^d)`. -/
def tmCoRP : Set (Set (List Bool)) := ⋃ d : ℕ, tmCoRTIME (polyCollection d)

/-- Unambiguous nondeterministic TM Blum class `UTIME(t)` (Table 1, criterion `(=, 1, =, 0)`). -/
def tmUTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection upCriterion t

/-- Unambiguous polynomial-time Blum class `UP := ⋃_{d} UTIME(n^d)`. -/
def tmUP : Set (Set (List Bool)) := ⋃ d : ℕ, tmUTIME (polyCollection d)

/-- Complement unambiguous TM Blum class `coUTIME(t)` (Table 1, criterion `(=, S - 1, =, S)`). -/
def tmCoUTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (coUpCriterion Bool) t

/-- Complement unambiguous polynomial-time Blum class `coUP := ⋃_{d} coUTIME(n^d)`. -/
def tmCoUP : Set (Set (List Bool)) := ⋃ d : ℕ, tmCoUTIME (polyCollection d)

/-- Parity TM Blum class `⊕TIME(t)` (Table 1, criterion `(≡_2, 1, ≡_2, 0)`). -/
def tmParityTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection parityCriterion t

/-- Parity polynomial-time Blum class `⊕P := ⋃_{d} ⊕TIME(n^d)`. -/
def tmParityP : Set (Set (List Bool)) := ⋃ d : ℕ, tmParityTIME (polyCollection d)

/-- Complement parity TM Blum class `co⊕TIME(t)` (Table 1, criterion `(≡_2, 0, ≡_2, 1)`). -/
def tmCoParityTIME (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection coParityCriterion t

/-- Complement parity polynomial-time Blum class `co⊕P := ⋃_{d} co⊕TIME(n^d)`. -/
def tmCoParityP : Set (Set (List Bool)) := ⋃ d : ℕ, tmCoParityTIME (polyCollection d)

/-- Modular counting TM Blum class `Mod_k TIME(t)` (Table 1, criterion `(≢_k, 0, ≡_k, 0)`). -/
def tmModTIME (k : ℕ) (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (modCriterion k) t

/-- Modular counting polynomial-time Blum class `Mod_k P := ⋃_{d} Mod_k TIME(n^d)`. -/
def tmModP (k : ℕ) : Set (Set (List Bool)) := ⋃ d : ℕ, tmModTIME k (polyCollection d)

/-- Complement modular counting TM Blum class `coMod_k TIME(t)` (Table 1, criterion `(≡_k, 0, ≢_k,
0)`). -/
def tmCoModTIME (k : ℕ) (t : ℕ → ℕ) : Set (Set (List Bool)) :=
  witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection (coModCriterion k) t

/-- Complement modular counting polynomial-time Blum class `coMod_k P := ⋃_{d} coMod_k TIME(n^d)`.
-/
def tmCoModP (k : ℕ) : Set (Set (List Bool)) := ⋃ d : ℕ, tmCoModTIME k (polyCollection d)

/-- Direct instantiation of **Theorem A** (`main_union_theorem`) on the two genuine multi-tape
Turing-machine Blum measures `![tmTimeMeasure, tmSpaceMeasure]` and `polyCollection`, proving
all fifteen items (i)--(xv) of **Corollary A** (`\label{cor:maincor}`, lines 501--521) plus the
parity rows of Table 1 on `tmTimeMeasure` and `tmSpaceMeasure`. -/
theorem corollary_A_tmBlum :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ d : ℕ, polyCollection d ≤ᶠ[atTop] t) ∧
      tmP = tmDTIME t ∧
      tmNP = tmNTIME t ∧
      tmCoNP = tmCoNTIME t ∧
      tmPP = tmPTIME t ∧
      tmBPP = tmBPTIME t ∧
      tmRP = tmRTIME t ∧
      tmCoRP = tmCoRTIME t ∧
      tmUP = tmUTIME t ∧
      tmCoUP = tmCoUTIME t ∧
      tmPSPACE = tmDSPACE t ∧
      tmParityP = tmParityTIME t ∧
      tmCoParityP = tmCoParityTIME t ∧
      (∀ k : ℕ, tmModP k = tmModTIME k t) ∧
      (∀ k : ℕ, tmCoModP k = tmCoModTIME k t) ∧
      (∀ k : ℕ, tmSigmaP k = tmSigmaTIME k t) ∧
      (∀ k : ℕ, tmPiP k = tmPiTIME k t) ∧
      (∀ ω : WitnessCriterion,
        witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection ω t =
          ⋃ d : ℕ, witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection ω
            (polyCollection d)) ∧
      (∀ (k : ℕ) (ω : WitnessCriterion),
        sigmaBlumClassOnLocus (stdWordPairing Bool) tmTimeMeasure polyCollection k t =
          (⋃ d : ℕ, sigmaBlumClassOnLocus (stdWordPairing Bool) tmTimeMeasure polyCollection k
            (polyCollection d)) ∧
        witnessBlumClassOnLocus (stdWordPairing Bool) tmTimeMeasure polyCollection ω t =
          (⋃ d : ℕ, witnessBlumClassOnLocus (stdWordPairing Bool) tmTimeMeasure polyCollection ω
            (polyCollection d))) := by
  let φs : Fin 2 → AcceptableNumbering Bool := fun _ ↦ tmWordNumbering
  let Φs : (i : Fin 2) → WordBlumMeasure (φs i) :=
    Fin.cases tmTimeMeasure (fun _ ↦ tmSpaceMeasure)
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_all⟩ :=
    main_union_theorem_combined (stdWordPairing Bool) Φs isAcceptableCollection_polyCollection
  have htime := fun (k : ℕ) (ω : WitnessCriterion) ↦ ht_all 0 k ω
  have hspace := (ht_all 1 0 existsCriterion).1
  refine ⟨t, ht_comp, ht_mono, ht_dom,
    (htime 0 existsCriterion).1.symm,
    (htime 0 existsCriterion).2.2.2.1.symm,
    (htime 0 (forallCriterion Bool)).2.2.2.1.symm,
    (htime 0 (ppCriterion Bool)).2.2.2.1.symm,
    (htime 0 (bpCriterion Bool)).2.2.2.1.symm,
    (htime 0 (rpCriterion Bool)).2.2.2.1.symm,
    (htime 0 (coRpCriterion Bool)).2.2.2.1.symm,
    (htime 0 upCriterion).2.2.2.1.symm,
    (htime 0 (coUpCriterion Bool)).2.2.2.1.symm,
    hspace.symm,
    (htime 0 parityCriterion).2.2.2.1.symm,
    (htime 0 coParityCriterion).2.2.2.1.symm,
    fun k ↦ (htime 0 (modCriterion k)).2.2.2.1.symm,
    fun k ↦ (htime 0 (coModCriterion k)).2.2.2.1.symm,
    fun k ↦ (htime k existsCriterion).2.1.symm,
    fun k ↦ (htime k existsCriterion).2.2.1.symm,
    fun ω ↦ (htime 0 ω).2.2.2.1,
    fun k ω ↦ ⟨(htime k ω).2.2.2.2.1, (htime k ω).2.2.2.2.2.2⟩⟩

end

/-! ### Part 2: Timed counterparts for upstream `Cslib.Complexity.{RP, UP, SigmaP, PiP}` -/

/-- One-sided-error fair-coin Turing-machine decidability within clock `t`: every run of `t a` steps
with fair coins has halted, acceptance probability is at least `1 / 2` for `a ∈ A`, and acceptance
probability is `0` for `a ∉ A`. -/
def DecidesWithOneSidedErrorInTime {k : ℕ} {State : Type} {α : Type*}
    (machine : MultiTapePTM k Bool State) (enc : α ↪ List Bool) (A : Set α) (t : α → ℕ) : Prop :=
  ∀ a, (∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom (t a) (machine.initialConfig (enc a)))).support,
      final.tapes.state = none) ∧
    (a ∈ A → 1 / 2 ≤ ProbComp.eval (machine.runClosed (t a) (enc a)) [true]) ∧
    (a ∉ A → ProbComp.eval (machine.runClosed (t a) (enc a)) [true] = 0)

/-- Enlarging an all-branches halting clock preserves `DecidesWithOneSidedErrorInTime`. -/
theorem DecidesWithOneSidedErrorInTime.mono {k : ℕ} {State : Type} {α : Type*}
    {machine : MultiTapePTM k Bool State} {enc : α ↪ List Bool} {A : Set α} {t t' : α → ℕ}
    (h : DecidesWithOneSidedErrorInTime machine enc A t) (ht : ∀ a, t a ≤ t' a) :
    DecidesWithOneSidedErrorInTime machine enc A t' := fun a ↦ by
  obtain ⟨hhalt, hyes, hno⟩ := h a
  refine ⟨?_, ?_, ?_⟩
  · rwa [machine.eval_runClosedConfigFrom_eq_of_halted _ (ht a) hhalt]
  · rwa [machine.eval_runClosed_eq_of_halted _ (ht a) hhalt]
  · rwa [machine.eval_runClosed_eq_of_halted _ (ht a) hhalt]

/-- Timed counterpart `RTIME enc t` of `Cslib.Complexity.RP enc`: problems decided with one-sided
error within time `c₁ * t |enc a| + c₂` by a finite-state binary fair-coin `MultiTapePTM`. -/
def cslibRTIME {α : Type*} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State),
      DecidesWithOneSidedErrorInTime machine enc A fun a ↦ c₁ * t (enc a).length + c₂}

/-- `cslibRTIME` absorbs affine constants `t₁ n ≤ C * t₂ n + C`. -/
theorem cslibRTIME_mono_of_le_mul_add {α : Type*} {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : cslibRTIME enc t₁ ⊆ cslibRTIME enc t₂ := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfin, machine,
    hA.mono fun _ ↦ Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂⟩

/-- `cslibRTIME` is monotone under almost-everywhere dominance `t₁ ≤ᶠ[atTop] t₂`. -/
theorem cslibRTIME_mono_of_eventually_le {α : Type*} {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    (h : t₁ ≤ᶠ[atTop] t₂) : cslibRTIME enc t₁ ⊆ cslibRTIME enc t₂ :=
  let ⟨_, hC⟩ := Nat.exists_le_mul_add_of_eventually_le h
  cslibRTIME_mono_of_le_mul_add hC

private lemma half_le_uniformList_map_iff {β : Type} (V : β × List Bool → Bool) (b : β) (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤ ((BitString.uniformList n).map fun w ↦ V (b, w)) true ↔
      2 ^ n ≤ 2 * acceptCount V b n := by
  rw [uniformList_acceptCount]
  have h2ne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have h2net : (2 ^ n : ℝ≥0∞) ≠ ⊤ := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2ne0) (Or.inl h2net)]
  have hmul : (1 / 2 : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  constructor
  · intro h
    have h2 := mul_le_mul_right h (2 : ℝ≥0∞)
    have hlhs : (2 : ℝ≥0∞) * (1 / 2 * 2 ^ n) = ((2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← mul_assoc, mul_comm (2 : ℝ≥0∞) (1 / 2), hmul, one_mul]; simp
    have hrhs : (2 : ℝ≥0∞) * (acceptCount V b n : ℝ≥0∞) =
        ((2 * acceptCount V b n : ℕ) : ℝ≥0∞) := by push_cast; rfl
    rw [hlhs, hrhs] at h2
    exact Nat.cast_le.mp h2
  · intro h
    have hcast : ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ((2 * acceptCount V b n : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr h
    have hhalf := mul_le_mul_right hcast (1 / 2 : ℝ≥0∞)
    have hrhs : (1 / 2 : ℝ≥0∞) * ((2 * acceptCount V b n : ℕ) : ℝ≥0∞) =
        (acceptCount V b n : ℝ≥0∞) := by
      push_cast; rw [← mul_assoc, hmul, one_mul]
    rw [hrhs] at hhalf
    simpa using hhalf

private lemma uniformList_map_eq_zero_iff {β : Type} (V : β × List Bool → Bool) (b : β) (n : ℕ) :
    ((BitString.uniformList n).map fun w ↦ V (b, w)) true = 0 ↔
      ∀ r : Fin n → Bool, V (b, List.ofFn r) = false := by
  rw [uniformList_acceptCount, ENNReal.div_eq_zero_iff]
  simp [acceptCount_eq_zero_iff]

/-- Upstream `Cslib.Complexity.RP enc` is the union of `cslibRTIME enc (· ^ d)` over all `d : ℕ`. -/
theorem mem_RP_iff_exists_mem_cslibRTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ RP enc ↔ ∃ d : ℕ, A ∈ cslibRTIME enc (· ^ d) := by
  rw [mem_RP]
  have htrue (μ : PMF Bool) : μ.map encBool [true] = μ true := by
    simp [PMF.map_apply, encBool_apply]
  constructor
  · rintro ⟨p, V, hV, hA⟩
    obtain ⟨k, State, hfinite, machine, c, d, heval, hhalt⟩ :=
      (isPPTOn_sampleVerify p hV).exists_halting_machine
    refine ⟨d, c * 2 ^ d, c, k, State, hfinite, machine,
      DecidesWithOneSidedErrorInTime.mono (t := fun a ↦ c * ((enc a).length + 1) ^ d)
        (fun a ↦ ⟨hhalt (enc a), fun ha ↦ ?_, fun hna ↦ ?_⟩)
        fun a ↦ Nat.mul_add_one_pow_le_two_pow c d _⟩
    · rw [← heval a, htrue, ProbComp.eval_map, BitString.eval_sampleList,
        half_le_uniformList_map_iff]
      exact (hA a).1 ha
    · rw [← heval a, htrue, ProbComp.eval_map, BitString.eval_sampleList,
        uniformList_map_eq_zero_iff]
      exact (hA a).2 hna
  · rintro ⟨d, c₁, c₂, k, State, hfinite, machine, hA⟩
    let p : Polynomial ℕ := Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂
    let V : List Bool × List Bool → Bool :=
      fun x ↦ decide (machine.runClosedCoins x.2 x.1 = [true])
    refine ⟨p, fun x ↦ V (enc x.1, x.2),
      MultiTapePTM.computableInPolyTime_decide_runClosedCoins machine, fun a ↦ ?_⟩
    have hevalP : p.eval (enc a).length = c₁ * (enc a).length ^ d + c₂ := by simp [p]
    let T := c₁ * (enc a).length ^ d + c₂
    have hpmf : ProbComp.eval (machine.runClosed T (enc a)) [true] =
        ((BitString.uniformList T).map fun w ↦ V (enc a, w)) true := by
      rw [machine.eval_runClosed_eq_map_coins]
      simp only [PMF.map_apply, V]
      refine tsum_congr fun w ↦ ?_
      by_cases hw : machine.runClosedCoins w (enc a) = [true]
      · simp [hw]
      · have hw' : [true] ≠ machine.runClosedCoins w (enc a) := fun h ↦ hw h.symm
        simp [hw, hw']
    have hcount : acceptCount (fun x : α × List Bool ↦ V (enc x.1, x.2)) a T =
        acceptCount V (enc a) T := rfl
    refine ⟨fun ha ↦ ?_, fun hna ↦ ?_⟩
    · rw [hevalP]
      exact hcount ▸ (half_le_uniformList_map_iff V (enc a) T).mp (hpmf ▸ (hA a).2.1 ha)
    · have hz := (uniformList_map_eq_zero_iff V (enc a) T).mp (hpmf ▸ (hA a).2.2 hna)
      intro r
      have hfn : List.ofFn r = List.ofFn (fun i : Fin T ↦ r (Fin.cast hevalP.symm i)) :=
        List.ext_getElem (by simp [T, hevalP]) fun _ _ _ ↦ by simp
      exact hfn ▸ hz fun i ↦ r (Fin.cast hevalP.symm i)

/-- Timed counterpart `UTIME enc t` of `Cslib.Complexity.UP enc`: problems whose characteristic
function lies in `Cslib.Complexity.SharpTIME enc t`. -/
def cslibUTIME {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ f ∈ SharpTIME enc t, (∀ a, f a ≤ 1) ∧ ∀ a, a ∈ A ↔ f a = 1}

/-- Upstream `Cslib.Complexity.UP enc` is the union of `cslibUTIME enc (· ^ d)` over all `d : ℕ`. -/
theorem mem_UP_iff_exists_mem_cslibUTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ UP enc ↔ ∃ d : ℕ, A ∈ cslibUTIME enc (· ^ d) :=
  ⟨fun ⟨f, hf, hle, hA⟩ ↦
    let ⟨d, hd⟩ := mem_SharpP_iff_exists_mem_SharpTIME.mp hf
    ⟨d, f, hd, hle, hA⟩,
    fun ⟨d, f, hf, hle, hA⟩ ↦ ⟨f, SharpTIME.subset_SharpP d hf, hle, hA⟩⟩

/-- Witness-independent alternating Turing-machine time class (`q = true` for `Σ_k TIME`, `q =
false` for `Π_k TIME`) matching Fox–Karamchedu Definition 3.3 over `Cslib.Complexity` verifiers: a
single binary finite-state `MultiTapeTM` computes the Boolean verifier `V` within time `O(t |enc
a|)` (independent of certificate length!) on every valid `k`-block certificate tuple `|w| = ∑
p_i(|enc a|)` and within time `O(t |encPair enc encBits x|)` on all encoded pairs `x`. -/
def cslibAltTIME (q : Bool) (k : ℕ) {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool)
      (c₁ c₂ : ℕ) (s : ℕ → ℕ) (m : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeTM m Bool State),
    ps.length = k ∧
    IsAlternatingVerifier enc q ps V A ∧
    (∀ (a : α) (w : List Bool),
      w.length = (ps.map fun p ↦ p.eval (enc a).length).sum →
      tm.ComputesInTimeAndSpace (encPair enc encBits (a, w)) [V (a, w)]
        (c₁ * t (enc a).length + c₂) (s (encPair enc encBits (a, w)).length)) ∧
    (∀ x : α × List Bool,
      tm.ComputesInTimeAndSpace (encPair enc encBits x) [V x]
        (c₁ * t (encPair enc encBits x).length + c₂) (s (encPair enc encBits x).length))}

/-- Witness-independent alternating time class `Σ_k TIME[t]` over `Cslib.Complexity` encodings. -/
def cslibSigmaTIME (k : ℕ) {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  cslibAltTIME true k enc t

/-- Witness-independent alternating time class `Π_k TIME[t]` over `Cslib.Complexity` encodings. -/
def cslibPiTIME (k : ℕ) {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  cslibAltTIME false k enc t

/-- `cslibAltTIME` absorbs affine constants `t₁ n ≤ C * t₂ n + C`. -/
theorem cslibAltTIME_mono_of_le_mul_add {q : Bool} {k : ℕ} {α : Type} {enc : α ↪ List Bool}
    {t₁ t₂ : ℕ → ℕ} {C : ℕ} (h : ∀ n, t₁ n ≤ C * t₂ n + C) :
    cslibAltTIME q k enc t₁ ⊆ cslibAltTIME q k enc t₂ := by
  rintro A ⟨ps, V, c₁, c₂, s, m, State, hfin, tm, hlen, hver, hon, hall⟩
  exact ⟨ps, V, c₁ * C, c₁ * C + c₂, s, m, State, hfin, tm, hlen, hver,
    fun a w hw ↦ ⟨(hon a w hw).1,
      (hon a w hw).2.1.mono (Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂), (hon a w hw).2.2⟩,
    fun x ↦ ⟨(hall x).1,
      (hall x).2.1.mono (Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂), (hall x).2.2⟩⟩

private lemma polySum_bound (ps : List (Polynomial ℕ)) :
    ∃ C D : ℕ, ∀ n : ℕ, 2 * n + 1 + (ps.map fun p ↦ p.eval n).sum ≤ C * (n + 1) ^ D := by
  induction ps with
  | nil => exact ⟨2, 1, fun n ↦ by simp⟩
  | cons p ps ih =>
    obtain ⟨C₁, D₁, h1⟩ := ih
    obtain ⟨C₂, D₂, h2⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
    refine ⟨C₁ + C₂, max D₁ D₂, fun n ↦ ?_⟩
    have hp1 : (n + 1) ^ D₁ ≤ (n + 1) ^ max D₁ D₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left D₁ D₂)
    have hp2 : (n + 1) ^ D₂ ≤ (n + 1) ^ max D₁ D₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right D₁ D₂)
    have hle1 := (h1 n).trans (Nat.mul_le_mul_left C₁ hp1)
    have hle2 := (h2 n).trans (Nat.mul_le_mul_left C₂ hp2)
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

private lemma mem_SigmaP_iff_exists_mem_cslibAltTIME {q : Bool} {k : ℕ} {α : Type}
    {enc : α ↪ List Bool} {A : Set α} :
    (∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool),
      ps.length = k ∧ ComputableInPolyTime V (encPair enc encBits) encBool ∧
      IsAlternatingVerifier enc q ps V A) ↔
    ∃ d : ℕ, A ∈ cslibAltTIME q k enc (· ^ d) := by
  constructor
  · rintro ⟨ps, V, hlen, ⟨tv, sv, htv, -, ⟨m, State, hfin, tm, htm⟩⟩, hver⟩
    obtain ⟨ct, dt, htv_le⟩ := polynomiallyBounded_iff_le.mp htv
    obtain ⟨cp, dp, hps_le⟩ := polySum_bound ps
    let D := max dt (dp * dt)
    have hpow_le : ∀ {e n : ℕ}, e ≤ D → n ^ e ≤ n ^ D + 1 := fun {e n} he ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.eq_zero_or_pos e with rfl | he0
        · simp
        · simp [Nat.zero_pow he0]
      · exact (Nat.pow_le_pow_right hn he).trans (Nat.le_succ _)
    let C₁ := ct * 2 ^ dt
    let C₂ := ct * (cp + 1) ^ dt * 2 ^ (dp * dt)
    let K := max C₁ C₂
    refine ⟨D, ps, V, K, 2 * K, sv, m, State, hfin, tm, hlen, hver, fun a w hw ↦ ?_, fun x ↦ ?_⟩
    · refine ⟨(htm (a, w)).1, (htm (a, w)).2.1.mono ?_, (htm (a, w)).2.2⟩
      set n := (enc a).length
      have hzlen : (encPair enc encBits (a, w)).length ≤ cp * (n + 1) ^ dp := by
        simpa [length_encPair, encBits, hw] using hps_le n
      have h1 : (encPair enc encBits (a, w)).length + 1 ≤ (cp + 1) * (n + 1) ^ dp := by
        have hpos : 1 ≤ (n + 1) ^ dp := Nat.one_le_pow _ _ (Nat.succ_pos n)
        rw [Nat.add_mul, one_mul]; omega
      have h2 : tv (encPair enc encBits (a, w)).length ≤
          ct * (cp + 1) ^ dt * (n + 1) ^ (dp * dt) :=
        (htv_le _).trans <| (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left h1 dt)).trans_eq
          (by rw [Nat.mul_pow, ← pow_mul, mul_assoc])
      have h3 := h2.trans (Nat.mul_add_one_pow_le_two_pow (ct * (cp + 1) ^ dt) (dp * dt) n)
      have h4 : C₂ * n ^ (dp * dt) ≤ K * n ^ D + K := by
        simpa [Nat.mul_add] using (Nat.mul_le_mul_right _ (le_max_right C₁ C₂)).trans
          (Nat.mul_le_mul_left K (hpow_le (le_max_right dt _)))
      have h5 : ct * (cp + 1) ^ dt ≤ K :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (dp * dt))).trans (le_max_right C₁ C₂)
      exact h3.trans ((Nat.add_le_add h4 h5).trans_eq (by ring))
    · refine ⟨(htm x).1, (htm x).2.1.mono ?_, (htm x).2.2⟩
      set N := (encPair enc encBits x).length
      have h1 := (htv_le N).trans (Nat.mul_add_one_pow_le_two_pow ct dt N)
      have h2 : C₁ * N ^ dt ≤ K * N ^ D + K := by
        simpa [Nat.mul_add] using (Nat.mul_le_mul_right _ (le_max_left C₁ C₂)).trans
          (Nat.mul_le_mul_left K (hpow_le (le_max_left dt _)))
      have h3 : ct ≤ K :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ dt)).trans (le_max_left C₁ C₂)
      exact h1.trans ((Nat.add_le_add h2 h3).trans_eq (by ring))
  · rintro ⟨d, ps, V, c₁, c₂, s, m, State, hfin, tm, hlen, hver, -, hall⟩
    have hdt : {x : α × List Bool | V x = true} ∈ DTIME (encPair enc encBits) (· ^ d) :=
      ⟨c₁, c₂, s, decidableInTimeAndSpace_iff.mpr ⟨V, ⟨m, State, hfin, tm, hall⟩, fun _ ↦ Iff.rfl⟩⟩
    obtain ⟨V', hV', hiff⟩ := mem_P_iff_exists_mem_DTIME.mpr ⟨d, hdt⟩
    have heq : V' = V := funext fun x ↦ Bool.eq_iff_iff.mpr (hiff x).symm
    exact ⟨ps, V, hlen, heq ▸ hV', hver⟩

/-- Upstream `Cslib.Complexity.SigmaP k enc` is the union of `cslibSigmaTIME k enc (· ^ d)`. -/
theorem mem_SigmaP_iff_exists_mem_cslibSigmaTIME {k : ℕ} {α : Type} {enc : α ↪ List Bool}
    {A : Set α} : A ∈ SigmaP k enc ↔ ∃ d : ℕ, A ∈ cslibSigmaTIME k enc (· ^ d) :=
  mem_SigmaP_iff_exists_mem_cslibAltTIME (q := true)

/-- Upstream `Cslib.Complexity.PiP k enc` is the union of `cslibPiTIME k enc (· ^ d)`. -/
theorem mem_PiP_iff_exists_mem_cslibPiTIME {k : ℕ} {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ PiP k enc ↔ ∃ d : ℕ, A ∈ cslibPiTIME k enc (· ^ d) :=
  mem_SigmaP_iff_exists_mem_cslibAltTIME (q := false)

/-! ### Part 3: Simultaneous diagonal union bound for all upstream `Cslib.Complexity` classes -/

private def bitWordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitWordsOfLen n).map (false :: ·) ++ (bitWordsOfLen n).map (true :: ·)

private lemma mem_bitWordsOfLen_iff {n : ℕ} {w : List Bool} :
    w ∈ bitWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [bitWordsOfLen, List.length_eq_zero_iff]
  | succ n ih =>
    rcases w with _ | ⟨_ | _, ws⟩ <;> simp [bitWordsOfLen, ih]

private lemma primrec_bitWordsOfLen : Primrec bitWordsOfLen := by
  have hstep : Primrec fun ws : List (List Bool) ↦
      ws.map (false :: ·) ++ ws.map (true :: ·) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂)
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [[]])
    (hstep.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id_eq] at ih ⊢; rw [Function.iterate_succ_apply', ih]; rfl

private lemma primrec_bitWordsUpTo : Primrec fun n : ℕ ↦
    (List.range (n + 1)).foldr (fun k acc ↦ bitWordsOfLen k ++ acc) [] :=
  Primrec.list_foldr (Primrec.list_range.comp Primrec.succ) (Primrec.const [])
    (Primrec.list_append.comp
      (primrec_bitWordsOfLen.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private lemma mem_bitWordsUpTo_iff {n : ℕ} {w : List Bool} :
    w ∈ (List.range (n + 1)).foldr (fun k acc ↦ bitWordsOfLen k ++ acc) [] ↔ w.length ≤ n := by
  have hfold : ∀ l : List ℕ,
      w ∈ l.foldr (fun k acc ↦ bitWordsOfLen k ++ acc) [] ↔ w.length ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih => rw [List.foldr_cons, List.mem_append, mem_bitWordsOfLen_iff, ih,
      List.mem_cons]
  rw [hfold, List.mem_range, Nat.lt_succ_iff]

private def listExistsBool {β : Type*} (l : List β) (p : β → Bool) : Bool :=
  l.foldr (fun b acc ↦ p b || acc) false

private lemma listExistsBool_eq_true_iff {β : Type*} {l : List β} {p : β → Bool} :
    listExistsBool l p = true ↔ ∃ b ∈ l, p b = true := by
  induction l with
  | nil => simp [listExistsBool]
  | cons a as ih =>
    simp only [listExistsBool, List.foldr_cons, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

private lemma listExistsBool_eq_false_iff {β : Type*} {l : List β} {p : β → Bool} :
    listExistsBool l p = false ↔ ∀ b ∈ l, p b = false := by
  induction l with
  | nil => simp [listExistsBool]
  | cons a as ih =>
    simp only [listExistsBool, List.foldr_cons, Bool.or_eq_false_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

private lemma computable_listExistsBool {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → List γ} {p : β → γ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun b ↦ listExistsBool (f b) (p b) := by
  have hor : Primrec fun l : List Bool ↦ l.foldr (· || ·) false :=
    Primrec.list_foldr Primrec.id (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (hor.to_comp.comp (Computable.list_map hf hp)).of_eq fun b ↦ ?_
  dsimp only [listExistsBool]
  induction f b with | nil => rfl | cons a as ih => simp [ih]

private def inRangeEncPairBits (z : List Bool) : Bool :=
  listExistsBool ((List.range (z.length + 1)).foldr (fun k acc ↦ bitWordsOfLen k ++ acc) [])
    fun a ↦ decide (z.take (frame a).length = frame a)

private lemma inRangeEncPairBits_eq_true_iff {z : List Bool} :
    inRangeEncPairBits z = true ↔ ∃ p : List Bool × List Bool, encPair encBits encBits p = z := by
  simp only [inRangeEncPairBits, listExistsBool_eq_true_iff, mem_bitWordsUpTo_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, htake⟩
    refine ⟨(a, z.drop (frame a).length), ?_⟩
    exact (congrArg (· ++ z.drop (frame a).length) htake).symm.trans
      (List.take_append_drop (frame a).length z)
  · rintro ⟨⟨a, w⟩, rfl⟩
    refine ⟨a, by simp; omega, ?_⟩
    change (frame a ++ w).take (frame a).length = frame a
    simp

private lemma computable_inRangeEncPairBits : Computable inRangeEncPairBits :=
  computable_listExistsBool (primrec_bitWordsUpTo.comp Primrec.list_length).to_comp
    (Primrec.eq.decide.to_comp.comp
      (Primrec.list_take.to_comp.comp
        (Primrec.list_length.to_comp.comp (computable_frame.comp Computable.snd))
        Computable.fst)
      (computable_frame.comp Computable.snd)).to₂

private lemma affine_poly_from_tail {P : List Bool → ℕ → Prop}
    (hmono : ∀ {x : List Bool} {B₁ B₂ : ℕ}, B₁ ≤ B₂ → P x B₁ → P x B₂)
    {t : ℕ → ℕ} {c₁ c₂ c g : ℕ}
    (hall : ∀ x : List Bool, P x (c₁ * t x.length + c₂))
    (htail : ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n → P x (c * n ^ g + c)) :
    ∃ K : ℕ, ∀ x : List Bool, P x (c * x.length ^ g + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let M := (Finset.range N).sup fun n ↦ c₁ * t n + c₂
  refine ⟨c + M, fun x ↦ ?_⟩
  rcases lt_or_ge x.length N with hlt | hge
  · refine hmono ?_ (hall x)
    have hsup := Finset.le_sup (f := fun n ↦ c₁ * t n + c₂) (Finset.mem_range.mpr hlt)
    omega
  · exact hmono (by omega) (hN x.length hge x rfl)

private lemma exists_cslib_raw_bound :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ d : ℕ, polyCollection d ≤ᶠ[atTop] t) ∧
      (∀ (d : Desc) (c : ℕ),
        (∀ x : List Bool, (simulate d (x.map eBit) (c * t x.length + c)).2 = true) →
        ∃ g : ℕ, ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n →
          (simulate d (x.map eBit) (c * n ^ g + c)).2 = true) ∧
      (∀ (d : Desc) (c : ℕ),
        (∀ p : List Bool × List Bool,
          let z := encPair encBits encBits p
          (simulate d (z.map eBit) (c * t z.length + c)).2 = true) →
        ∃ g : ℕ, ∀ᶠ n in atTop, ∀ p : List Bool × List Bool,
          let z := encPair encBits encBits p
          z.length = n → (simulate d (z.map eBit) (c * n ^ g + c)).2 = true) ∧
      (∀ (d : Desc) (c : ℕ),
        (∀ x : List Bool, haltsInSpaceBool d (x.map eBit) (c * t x.length + c) = true) →
        ∃ g : ℕ, ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n →
          haltsInSpaceBool d (x.map eBit) (c * n ^ g + c) = true) ∧
      (∀ (d : Desc) (c : ℕ),
        (∀ x : List Bool, ntmRunsInTimeBool d (x.map eBit) (c * t x.length + c) = true) →
        ∃ g : ℕ, ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n →
          ntmRunsInTimeBool d (x.map eBit) (c * n ^ g + c) = true) := by
  have hF := isAcceptableCollection_polyCollection
  let viol : ℕ → ℕ → ℕ → Bool := fun r n B ↦
    let tag := r % 4
    let dc := (r / 4).unpair
    let d := descOfCode dc.1
    let c := dc.2
    let budget := c * B + c
    if tag = 0 then
      listExistsBool (bitWordsOfLen n) fun x ↦ !(simulate d (x.map eBit) budget).2
    else if tag = 1 then
      listExistsBool (bitWordsOfLen n) fun z ↦
        inRangeEncPairBits z && !(simulate d (z.map eBit) budget).2
    else if tag = 2 then
      listExistsBool (bitWordsOfLen n) fun x ↦ !haltsInSpaceBool d (x.map eBit) budget
    else
      listExistsBool (bitWordsOfLen n) fun x ↦ !ntmRunsInTimeBool d (x.map eBit) budget
  have hviol_comp : Computable fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2 := by
    have heBitMap : Primrec fun x : List Bool ↦ x.map eBit :=
      Primrec.list_map Primrec.id ((Primrec.dom_finite eBit).comp Primrec.snd).to₂
    have htag : Computable fun p : ℕ × ℕ × ℕ ↦ p.1 % 4 :=
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 4)).to_comp
    have hdc : Computable fun p : ℕ × ℕ × ℕ ↦ (p.1 / 4).unpair :=
      (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.fst (Primrec.const 4))).to_comp
    have hd : Computable fun p : ℕ × ℕ × ℕ ↦ descOfCode (p.1 / 4).unpair.1 :=
      primrec_descOfCode.to_comp.comp (Computable.fst.comp hdc)
    have hbud : Computable fun p : ℕ × ℕ × ℕ ↦
        (p.1 / 4).unpair.2 * p.2.2 + (p.1 / 4).unpair.2 :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hdc)
          (Computable.snd.comp Computable.snd))
        (Computable.snd.comp hdc)
    have hws : Computable fun p : ℕ × ℕ × ℕ ↦ bitWordsOfLen p.2.1 :=
      (primrec_bitWordsOfLen.comp (Primrec.fst.comp Primrec.snd)).to_comp
    have htriple : Computable fun q : (ℕ × ℕ × ℕ) × List Bool ↦
        (descOfCode (q.1.1 / 4).unpair.1, q.2.map eBit,
          (q.1.1 / 4).unpair.2 * q.1.2.2 + (q.1.1 / 4).unpair.2) :=
      Computable.pair (hd.comp Computable.fst)
        (Computable.pair (heBitMap.to_comp.comp Computable.snd) (hbud.comp Computable.fst))
    have hsimNot : Computable fun q : (ℕ × ℕ × ℕ) × List Bool ↦
        !(simulate (descOfCode (q.1.1 / 4).unpair.1) (q.2.map eBit)
          ((q.1.1 / 4).unpair.2 * q.1.2.2 + (q.1.1 / 4).unpair.2)).2 :=
      (Primrec.not.comp (Primrec.snd.comp primrec_simulate)).to_comp.comp
        (g := fun q : (ℕ × ℕ × ℕ) × List Bool ↦
          (descOfCode (q.1.1 / 4).unpair.1, q.2.map eBit,
            (q.1.1 / 4).unpair.2 * q.1.2.2 + (q.1.1 / 4).unpair.2)) htriple
    have hb0 := computable_listExistsBool hws hsimNot.to₂
    have hb1 := computable_listExistsBool hws
      (Primrec.and.to_comp.comp (computable_inRangeEncPairBits.comp Computable.snd) hsimNot).to₂
    have hb2 := computable_listExistsBool hws
      ((Primrec.not.comp primrec_haltsInSpaceBool).to_comp.comp
        (g := fun q : (ℕ × ℕ × ℕ) × List Bool ↦
          (descOfCode (q.1.1 / 4).unpair.1, q.2.map eBit,
            (q.1.1 / 4).unpair.2 * q.1.2.2 + (q.1.1 / 4).unpair.2)) htriple).to₂
    have hb3 := computable_listExistsBool hws
      ((Primrec.not.comp primrec_ntmRunsInTimeBool).to_comp.comp
        (g := fun q : (ℕ × ℕ × ℕ) × List Bool ↦
          (descOfCode (q.1.1 / 4).unpair.1, q.2.map eBit,
            (q.1.1 / 4).unpair.2 * q.1.2.2 + (q.1.1 / 4).unpair.2)) htriple).to₂
    have heq (k : ℕ) : Computable fun p : ℕ × ℕ × ℕ ↦ decide (p.1 % 4 = k) :=
      Primrec.eq.decide.to_comp.comp htag (Computable.const k)
    refine (Computable.cond (heq 0) hb0
      (Computable.cond (heq 1) hb1 (Computable.cond (heq 2) hb2 hb3))).of_eq
      fun ⟨r, n, B⟩ ↦ ?_
    dsimp only [viol]
    rcases (show r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ (r % 4 ≠ 0 ∧ r % 4 ≠ 1 ∧ r % 4 ≠ 2)
      by omega) with h | h | h | ⟨h0, h1, h2⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h0, h1, h2]
  have hviol_mono : ∀ {r n B₁ B₂ : ℕ}, B₁ ≤ B₂ → viol r n B₁ = false → viol r n B₂ = false := by
    intro r n B₁ B₂ h12 hv
    have hbud : (r / 4).unpair.2 * B₁ + (r / 4).unpair.2 ≤
        (r / 4).unpair.2 * B₂ + (r / 4).unpair.2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h12) _
    dsimp only [viol] at hv ⊢
    split_ifs at hv ⊢
    · simp only [listExistsBool_eq_false_iff, Bool.not_eq_false'] at hv ⊢
      intro x hx
      have h1 : simulate _ _ _ = (_, true) := Prod.ext rfl (hv x hx)
      exact congrArg Prod.snd (simulate_eq_of_halted hbud h1)
    · simp only [listExistsBool_eq_false_iff, Bool.and_eq_false_imp, Bool.not_eq_false'] at hv ⊢
      intro z hz hr
      have h1 : simulate _ _ _ = (_, true) := Prod.ext rfl (hv z hz hr)
      exact congrArg Prod.snd (simulate_eq_of_halted hbud h1)
    · simp only [listExistsBool_eq_false_iff, Bool.not_eq_false'] at hv ⊢
      exact fun x hx ↦ haltsInSpaceBool_mono hbud (hv x hx)
    · simp only [listExistsBool_eq_false_iff, Bool.not_eq_false'] at hv ⊢
      exact fun x hx ↦ ntmRunsInTimeBool_mono hbud (hv x hx)
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_diag⟩ :=
    exists_computable_monotone_diagonal_union_bound hF.computable hF.eventually_le hF.monotone
      hF.exists_unbounded hviol_comp hviol_mono
  have hcode (tag : ℕ) (d : Desc) (c : ℕ) (htag : tag < 4) :
      (4 * Nat.pair (Encodable.encode d) c + tag) % 4 = tag ∧
      ((4 * Nat.pair (Encodable.encode d) c + tag) / 4).unpair = (Encodable.encode d, c) :=
    ⟨by omega, by rw [show (4 * Nat.pair (Encodable.encode d) c + tag) / 4 =
        Nat.pair (Encodable.encode d) c by omega, Nat.unpair_pair]⟩
  refine ⟨t, ht_comp, ht_mono, ht_dom, ?_, ?_, ?_, ?_⟩
  · intro d c hall
    obtain ⟨hm, hd⟩ := hcode 0 d c (by omega)
    obtain ⟨g, hg⟩ := ht_diag (4 * Nat.pair (Encodable.encode d) c + 0)
      (Eventually.of_forall fun n ↦ by
        simp only [viol, hm, ↓reduceIte, hd, descOfCode_encode, listExistsBool_eq_false_iff,
          mem_bitWordsOfLen_iff, Bool.not_eq_false']
        exact fun x hx ↦ hx ▸ hall x)
    refine ⟨g, hg.mono fun n hn x hx ↦ ?_⟩
    simp only [viol, hm, ↓reduceIte, hd, descOfCode_encode, listExistsBool_eq_false_iff,
      mem_bitWordsOfLen_iff, Bool.not_eq_false', polyCollection_apply] at hn
    exact hn x hx
  · intro d c hall
    obtain ⟨hm, hd⟩ := hcode 1 d c (by omega)
    obtain ⟨g, hg⟩ := ht_diag (4 * Nat.pair (Encodable.encode d) c + 1)
      (Eventually.of_forall fun n ↦ by
        simp only [viol, hm, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hd, descOfCode_encode,
          listExistsBool_eq_false_iff, mem_bitWordsOfLen_iff, Bool.and_eq_false_imp,
          inRangeEncPairBits_eq_true_iff, Bool.not_eq_false']
        rintro z rfl ⟨p, rfl⟩
        exact hall p)
    refine ⟨g, hg.mono fun n hn p hp ↦ ?_⟩
    simp only [viol, hm, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hd, descOfCode_encode,
      listExistsBool_eq_false_iff, mem_bitWordsOfLen_iff, Bool.and_eq_false_imp,
      inRangeEncPairBits_eq_true_iff, Bool.not_eq_false', polyCollection_apply] at hn
    exact hn (encPair encBits encBits p) hp ⟨p, rfl⟩
  · intro d c hall
    obtain ⟨hm, hd⟩ := hcode 2 d c (by omega)
    obtain ⟨g, hg⟩ := ht_diag (4 * Nat.pair (Encodable.encode d) c + 2)
      (Eventually.of_forall fun n ↦ by
        simp only [viol, hm, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hd,
          descOfCode_encode, listExistsBool_eq_false_iff, mem_bitWordsOfLen_iff,
          Bool.not_eq_false']
        exact fun x hx ↦ hx ▸ hall x)
    refine ⟨g, hg.mono fun n hn x hx ↦ ?_⟩
    simp only [viol, hm, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hd,
      descOfCode_encode, listExistsBool_eq_false_iff, mem_bitWordsOfLen_iff, Bool.not_eq_false',
      polyCollection_apply] at hn
    exact hn x hx
  · intro d c hall
    obtain ⟨hm, hd⟩ := hcode 3 d c (by omega)
    obtain ⟨g, hg⟩ := ht_diag (4 * Nat.pair (Encodable.encode d) c + 3)
      (Eventually.of_forall fun n ↦ by
        simp only [viol, hm, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hd, descOfCode_encode,
          listExistsBool_eq_false_iff, mem_bitWordsOfLen_iff, Bool.not_eq_false']
        exact fun x hx ↦ hx ▸ hall x)
    refine ⟨g, hg.mono fun n hn x hx ↦ ?_⟩
    simp only [viol, hm, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hd, descOfCode_encode, listExistsBool_eq_false_iff,
      mem_bitWordsOfLen_iff, Bool.not_eq_false', polyCollection_apply] at hn
    exact hn x hx

private lemma ptm_all_halted_iff_runsInTime {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (x : List Bool) (T : ℕ) :
    (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom T (machine.initialConfig x))).support,
      final.tapes.state = none) ↔
    machine.toNTM.RunsInTime x T := by
  constructor
  · exact machine.runsInTime_toNTM
  · intro hruns final hfin
    obtain ⟨π, hhead, hlen, hlast⟩ :=
      (machine.mem_support_runClosedConfigFrom_iff).mp hfin
    rw [← hlast]
    exact hruns ⟨π, hhead⟩ hlen.ge

private lemma ptm_eval_runClosed_congr {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (x : List Bool) {T₁ T₂ : ℕ}
    (h₁ : ∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom T₁ (machine.initialConfig x))).support,
      final.tapes.state = none)
    (h₂ : ∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom T₂ (machine.initialConfig x))).support,
      final.tapes.state = none) :
    ProbComp.eval (machine.runClosed T₁ x) = ProbComp.eval (machine.runClosed T₂ x) := by
  have h1 := machine.eval_runClosed_eq_of_halted x (Nat.le_max_left T₁ T₂) h₁
  have h2 := machine.eval_runClosed_eq_of_halted x (Nat.le_max_right T₁ T₂) h₂
  exact h1.symm.trans h2

private lemma det_halted_of_runsInTime {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (x : List Bool) (T : ℕ) (h : tm.RunsInTime x T) :
    (tm.runFrom (tm.initCfg x) T).Halted := by
  have hh : (MultiTapeNTM.ComputationPath.ofDeterministic tm x T).toRunPath.last.Halted :=
    h (MultiTapeNTM.ComputationPath.ofDeterministic tm x T) le_rfl
  rwa [MultiTapeTM.computationPath_last_eq_runFrom] at hh

private lemma ctm_haltsWithin_iff_runsInTime {k : ℕ} {State : Type}
    {machine : MultiTapeCTM k Bool State} (hnon : machine.Nonblocking)
    (x : List Bool) (T : ℕ) :
    machine.HaltsWithin T (Cfg.init machine.initial x) ↔ machine.toNTM.RunsInTime x T := by
  refine ⟨fun hh π hT ↦ hh.paths_halted π.1 π.2 hT, fun hr ↦ ?_⟩
  have haux : ∀ (fuel : ℕ) (cfg : Cfg k Bool State x) (π : machine.toNTM.RunPath x),
      π.head = machine.toNTM.initCfg x → π.last = cfg →
      (∀ ρ : machine.toNTM.ComputationPath x, π.length + fuel ≤ ρ.length → ρ.last.Halted) →
      machine.HaltsWithin fuel cfg := fun fuel ↦ by
    induction fuel with
    | zero => intro cfg π hh hl hsub; exact .halt (hl ▸ hsub ⟨π, hh⟩ (by simp))
    | succ fuel ih =>
      intro cfg π hh hl hsub
      cases hs : cfg.state with
      | none => exact .halt hs
      | some st =>
        refine .step (hnon.actions_ne_nil cfg (by simp [hs])) fun idx ↦ ?_
        have hnotH : ¬ cfg.Halted := by simp [Cfg.Halted, hs]
        let nxt : Cfg k Bool State x := (machine.actions cfg)[idx.1].apply cfg
        have hstep : machine.toNTM.Step π.last nxt := by
          rw [hl]
          exact (machine.step_toNTM_iff hnotH).mpr
            ⟨idx.1, (machine.step?_eq_some_iff ..).mpr ⟨idx.2, rfl⟩⟩
        exact ih nxt (π.snoc nxt hstep) (by simpa using hh) (RelSeries.last_snoc ..)
          fun ρ hρ ↦ hsub ρ (by rw [RelSeries.snoc_length] at hρ; omega)
  exact haux T _ (RelSeries.singleton _ (machine.toNTM.initCfg x)) rfl rfl
    fun ρ hρ ↦ hr ρ (by rw [RelSeries.singleton_length, zero_add] at hρ; exact hρ)

private lemma tm_computesInTime_of_desc {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) {tm : MultiTapeTM k Bool State} {x y : List Bool} {T S : ℕ}
    (hcomp : tm.Computes x y)
    (hsim : (simulate (desc eS eBit tm) (x.map eBit) T).2 = true)
    (hsp : tm.RunsInSpace x S) :
    tm.ComputesInTimeAndSpace x y T S := by
  have hhalt : (tm.runFrom (tm.initCfg x) T).Halted := by
    rw [simulate_desc, Option.isNone_iff_eq_none] at hsim
    exact hsim
  exact ⟨hcomp, runsInTime_of_halted hhalt, hsp⟩

private lemma mul_add_le_max_mul_add {c₁ c₂ a b : ℕ} (h : a ≤ b) :
    c₁ * a + c₂ ≤ max c₁ c₂ * b + max c₁ c₂ :=
  Nat.add_le_add (Nat.mul_le_mul (le_max_left c₁ c₂) h) (le_max_right c₁ c₂)

private lemma all_cslib_identities_of_le {t t₀ : ℕ → ℕ}
    (hle : ∀ n, t n ≤ t₀ n)
    (hdom : ∀ d : ℕ, (fun n ↦ n ^ d) ≤ᶠ[atTop] t)
    (hD : ∀ x : List Bool, x.length = (encBits x).length)
    (h0 : ∀ (d : Desc) (c : ℕ),
      (∀ x : List Bool, (simulate d (x.map eBit) (c * t₀ x.length + c)).2 = true) →
      ∃ g : ℕ, ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n →
        (simulate d (x.map eBit) (c * n ^ g + c)).2 = true)
    (h1 : ∀ (d : Desc) (c : ℕ),
      (∀ p : List Bool × List Bool,
        let z := encPair encBits encBits p
        (simulate d (z.map eBit) (c * t₀ z.length + c)).2 = true) →
      ∃ g : ℕ, ∀ᶠ n in atTop, ∀ p : List Bool × List Bool,
        let z := encPair encBits encBits p
        z.length = n → (simulate d (z.map eBit) (c * n ^ g + c)).2 = true)
    (h2 : ∀ (d : Desc) (c : ℕ),
      (∀ x : List Bool, haltsInSpaceBool d (x.map eBit) (c * t₀ x.length + c) = true) →
      ∃ g : ℕ, ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n →
        haltsInSpaceBool d (x.map eBit) (c * n ^ g + c) = true)
    (h3 : ∀ (d : Desc) (c : ℕ),
      (∀ x : List Bool, ntmRunsInTimeBool d (x.map eBit) (c * t₀ x.length + c) = true) →
      ∃ g : ℕ, ∀ᶠ n in atTop, ∀ x : List Bool, x.length = n →
        ntmRunsInTimeBool d (x.map eBit) (c * n ^ g + c) = true) :
    P encBits = DTIME encBits t ∧
    P (encPair encBits encBits) = DTIME (encPair encBits encBits) t ∧
    NP encBits = NTIME encBits t ∧
    coNP encBits = compl ⁻¹' NTIME encBits t ∧
    PP encBits = PPTIME encBits t ∧
    BPP encBits = BPTIME encBits t ∧
    BPP encBits = BPOp encBits (DTIME (encPair encBits encBits) t) ∧
    RP encBits = cslibRTIME encBits t ∧
    coRP encBits = compl ⁻¹' cslibRTIME encBits t ∧
    UP encBits = cslibUTIME encBits t ∧
    coUP encBits = compl ⁻¹' cslibUTIME encBits t ∧
    PSPACE encBits = DSPACE encBits t ∧
    SharpP encBits = SharpTIME encBits t ∧
    ParityP encBits = ParityTIME encBits t ∧
    ParityP encBits = ParityOp encBits (DTIME (encPair encBits encBits) t) ∧
    (∀ k : ℕ, ModP k encBits = ModTIME k encBits t) ∧
    (∀ k : ℕ, coModP k encBits = compl ⁻¹' ModTIME k encBits t) ∧
    (∀ k : ℕ, SigmaP k encBits = cslibSigmaTIME k encBits t) ∧
    (∀ k : ℕ, PiP k encBits = cslibPiTIME k encBits t) ∧
    AP encBits = ATIME encBits t := by
  let _ := hD
  have hmul (d : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ^ d ≤ C * t n + C :=
    Nat.exists_le_mul_add_of_eventually_le (hdom d)
  have hNTM_collapse : ∀ {k : ℕ} {State : Type} [Finite State]
      (ntm : MultiTapeNTM k Bool State) (c₁ c₂ : ℕ),
      (∀ x : List Bool, ntm.RunsInTime x (c₁ * t x.length + c₂)) →
      ∃ g c K : ℕ, ∀ x : List Bool, ntm.RunsInTime x (c * x.length ^ g + K) := by
    intro k State hfin ntm c₁ c₂ hruns
    cases nonempty_fintype State
    let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
    let c := max c₁ c₂
    have hc : ∀ x : List Bool, c₁ * t x.length + c₂ ≤ c * t₀ x.length + c := fun x ↦ by
      have h1 : c₁ * t x.length ≤ c * t₀ x.length := Nat.mul_le_mul (le_max_left ..) (hle _)
      have h2 : c₂ ≤ c := le_max_right ..
      omega
    obtain ⟨g, hg⟩ := h3 (descN eS eBit ntm) c fun x ↦
      (ntmRunsInTimeBool_descN_iff eS ntm x _).mpr ((hruns x).mono (hc x))
    obtain ⟨K, hK⟩ := affine_poly_from_tail (P := fun x B ↦ ntm.RunsInTime x B)
      (fun hB hr ↦ hr.mono hB) hruns
      (hg.mono fun n hn x hx ↦ (ntmRunsInTimeBool_descN_iff eS ntm x _).mp (hn x hx))
    exact ⟨g, c, K, hK⟩
  have hP : P encBits = DTIME encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_P_iff_exists_mem_DTIME.mp hA
      exact DTIME_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, s, hdec⟩ := hA
      obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
      cases nonempty_fintype State
      let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
      let c := max c₁ c₂
      have hsim_all : ∀ x : List Bool,
          (simulate (desc eS eBit tm) (x.map eBit) (c * t₀ x.length + c)).2 = true := fun x ↦ by
        have hh := det_halted_of_runsInTime tm x _
          ((htm x).2.1.mono (mul_add_le_max_mul_add (hle x.length)))
        rwa [simulate_desc, Option.isNone_iff_eq_none]
      obtain ⟨g, hg⟩ := h0 (desc eS eBit tm) c hsim_all
      obtain ⟨K, hK⟩ := affine_poly_from_tail
        (P := fun x B ↦ (simulate (desc eS eBit tm) (x.map eBit) B).2 = true)
        (fun hB hs ↦ congrArg Prod.snd (simulate_eq_of_halted hB (Prod.ext rfl hs)))
        (fun x ↦ by
          rw [simulate_desc, Option.isNone_iff_eq_none]
          exact det_halted_of_runsInTime tm x _ (htm x).2.1)
        hg
      exact mem_P_iff_exists_mem_DTIME.mpr ⟨g, c, K, s, decidableInTimeAndSpace_iff.mpr
        ⟨f, ⟨k, State, hfin, tm, fun x ↦ tm_computesInTime_of_desc eS (htm x).1 (hK x) (htm x).2.2⟩,
          hf⟩⟩
  have hPpair : P (encPair encBits encBits) = DTIME (encPair encBits encBits) t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_P_iff_exists_mem_DTIME.mp hA
      exact DTIME_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, s, hdec⟩ := hA
      obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
      cases nonempty_fintype State
      let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
      let c := max c₁ c₂
      have hsim_p : ∀ p : List Bool × List Bool,
          let z := encPair encBits encBits p
          (simulate (desc eS eBit tm) (z.map eBit) (c₁ * t z.length + c₂)).2 = true := fun p ↦ by
        dsimp only
        rw [simulate_desc, Option.isNone_iff_eq_none]
        exact det_halted_of_runsInTime tm (encPair encBits encBits p) _ (htm p).2.1
      obtain ⟨g, hg⟩ := h1 (desc eS eBit tm) c fun p ↦
        congrArg Prod.snd (simulate_eq_of_halted
          (mul_add_le_max_mul_add (hle (encPair encBits encBits p).length))
          (Prod.ext rfl (hsim_p p)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hg
      let M := (Finset.range N).sup fun n ↦ c₁ * t n + c₂
      refine mem_P_iff_exists_mem_DTIME.mpr ⟨g, c, c + M, s, decidableInTimeAndSpace_iff.mpr
        ⟨f, ⟨k, State, hfin, tm, fun p ↦ ?_⟩, hf⟩⟩
      set z := encPair encBits encBits p
      have hsimK : (simulate (desc eS eBit tm) (z.map eBit) (c * z.length ^ g + (c + M))).2 =
          true := by
        rcases lt_or_ge z.length N with hlt | hge
        · have hsup : c₁ * t z.length + c₂ ≤ M :=
            Finset.le_sup (f := fun n ↦ c₁ * t n + c₂) (Finset.mem_range.mpr hlt)
          exact congrArg Prod.snd
            (simulate_eq_of_halted (hsup.trans (by omega)) (Prod.ext rfl (hsim_p p)))
        · exact congrArg Prod.snd
            (simulate_eq_of_halted (by omega) (Prod.ext rfl (hN z.length hge p rfl)))
      exact tm_computesInTime_of_desc eS (htm p).1 hsimK (htm p).2.2
  have hNP : NP encBits = NTIME encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_NP_iff_exists_mem_NTIME.mp hA
      exact NTIME_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, k, State, hfin, ntm, hdec⟩ := hA
      obtain ⟨g, c, K, hK⟩ := hNTM_collapse ntm c₁ c₂ fun x ↦ (hdec x).1
      exact mem_NP_iff_exists_mem_NTIME.mpr
        ⟨g, c, K, k, State, hfin, ntm, fun x ↦ ⟨hK x, (hdec x).2⟩⟩
  have hcoNP : coNP encBits = compl ⁻¹' NTIME encBits t := by
    ext A; change Aᶜ ∈ NP encBits ↔ Aᶜ ∈ NTIME encBits t; rw [hNP]
  have hPP : PP encBits = PPTIME encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, c₁, c₂, k, State, hfin, machine, hdec⟩ := mem_PP_iff_exists_mem_PPTIME.mp hA
      obtain ⟨C, hC⟩ := hmul d
      exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfin, machine,
        hdec.mono fun x ↦ Nat.mul_add_le_mul_add_of_le_mul_add (hC _) c₁ c₂⟩
    · obtain ⟨c₁, c₂, k, State, hfin, machine, hdec⟩ := hA
      obtain ⟨g, c, K, hK⟩ := hNTM_collapse machine.toNTM c₁ c₂ fun x ↦
        (ptm_all_halted_iff_runsInTime machine x _).mp (hdec x).1
      refine mem_PP_iff_exists_mem_PPTIME.mpr ⟨g, c, K, k, State, hfin, machine, fun x ↦ ?_⟩
      have hh' := (ptm_all_halted_iff_runsInTime machine x _).mpr (hK x)
      have heq := ptm_eval_runClosed_congr machine x (hdec x).1 hh'
      exact ⟨hh', heq ▸ (hdec x).2⟩
  have hBPP : BPP encBits = BPTIME encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_BPP_iff_exists_mem_BPTIME.mp hA
      exact BPTIME_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, k, State, hfin, machine, hdec⟩ := hA
      obtain ⟨g, c, K, hK⟩ := hNTM_collapse machine.toNTM c₁ c₂ fun x ↦
        (ptm_all_halted_iff_runsInTime machine x _).mp (hdec x).1
      refine mem_BPP_iff_exists_mem_BPTIME.mpr ⟨g, c, K, k, State, hfin, machine, fun x ↦ ?_⟩
      have hh' := (ptm_all_halted_iff_runsInTime machine x _).mpr (hK x)
      have heq := ptm_eval_runClosed_congr machine x (hdec x).1 hh'
      exact ⟨hh', heq ▸ (hdec x).2⟩
  have hBPOp : BPP encBits = BPOp encBits (DTIME (encPair encBits encBits) t) := by
    rw [← hPpair, BPOp_P]
  have hRP : RP encBits = cslibRTIME encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_RP_iff_exists_mem_cslibRTIME.mp hA
      exact cslibRTIME_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, k, State, hfin, machine, hdec⟩ := hA
      obtain ⟨g, c, K, hK⟩ := hNTM_collapse machine.toNTM c₁ c₂ fun x ↦
        (ptm_all_halted_iff_runsInTime machine x _).mp (hdec x).1
      refine mem_RP_iff_exists_mem_cslibRTIME.mpr ⟨g, c, K, k, State, hfin, machine, fun x ↦ ?_⟩
      have hh' := (ptm_all_halted_iff_runsInTime machine x _).mpr (hK x)
      have heq := ptm_eval_runClosed_congr machine x (hdec x).1 hh'
      exact ⟨hh', heq ▸ (hdec x).2.1, heq ▸ (hdec x).2.2⟩
  have hcoRP : coRP encBits = compl ⁻¹' cslibRTIME encBits t := by
    ext A; change Aᶜ ∈ RP encBits ↔ Aᶜ ∈ cslibRTIME encBits t; rw [hRP]
  have hSharpP : SharpP encBits = SharpTIME encBits t := by
    refine Set.Subset.antisymm (fun f hf ↦ ?_) (fun f hf ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_SharpP_iff_exists_mem_SharpTIME.mp hf
      obtain ⟨C, hC⟩ := hmul d
      exact SharpTIME_mono_of_le_mul_add hC hd
    · obtain ⟨c₁, c₂, k, State, hfin, machine, hnon, hm⟩ := hf
      obtain ⟨g, c, K, hK⟩ := hNTM_collapse machine.toNTM c₁ c₂ fun x ↦
        (ctm_haltsWithin_iff_runsInTime hnon x _).mp (hm x).1
      refine mem_SharpP_iff_exists_mem_SharpTIME.mpr ⟨g, c, K, k, State, hfin, machine, hnon,
        fun x ↦ ?_⟩
      have hh' := (ctm_haltsWithin_iff_runsInTime hnon x _).mpr (hK x)
      refine ⟨hh', ?_⟩
      have hb1 := (hm x).1.branchCount_eq
        (Nat.le_max_left (c₁ * t x.length + c₂) (c * x.length ^ g + K)) (· == [true])
      have hb2 := hh'.branchCount_eq
        (Nat.le_max_right (c₁ * t x.length + c₂) (c * x.length ^ g + K)) (· == [true])
      exact hb2.symm.trans (hb1.trans (hm x).2)
  have hUP : UP encBits = cslibUTIME encBits t := by
    ext A; simp only [UP, cslibUTIME, Set.mem_ofPred_eq, hSharpP]
  have hcoUP : coUP encBits = compl ⁻¹' cslibUTIME encBits t := by
    ext A; change Aᶜ ∈ UP encBits ↔ Aᶜ ∈ cslibUTIME encBits t; rw [hUP]
  have hPSPACE : PSPACE encBits = DSPACE encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_PSPACE_iff_exists_mem_DSPACE.mp hA
      exact DSPACE_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, timeFn, hdec⟩ := hA
      obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
      cases nonempty_fintype State
      let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
      let d := desc eS eBit tm
      let c := max c₁ c₂
      have hsp_x : ∀ x : List Bool,
          haltsInSpaceBool d (x.map eBit) (c₁ * t x.length + c₂) = true := fun x ↦ by
        obtain ⟨⟨u, hhu, -⟩, -, hsp⟩ := htm x
        have hsim_u : (simulate d (x.map eBit) u).2 = true := by
          rw [simulate_desc, Option.isNone_iff_eq_none]; exact hhu
        obtain ⟨m, hm, hmu⟩ := exists_tmHaltingSteps_le_iff.mpr hsim_u
        refine haltsInSpaceBool_eq_true_iff.mpr ⟨m, hm, ?_⟩
        rw [simSpace_desc]
        exact hsp ⟨MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) m, rfl⟩
      obtain ⟨g, hg⟩ := h2 d c fun x ↦
        haltsInSpaceBool_mono (mul_add_le_max_mul_add (hle x.length)) (hsp_x x)
      obtain ⟨K, hK⟩ := affine_poly_from_tail
        (P := fun x S ↦ haltsInSpaceBool d (x.map eBit) S = true)
        (fun hS hs ↦ haltsInSpaceBool_mono hS hs) hsp_x hg
      refine mem_PSPACE_iff_exists_mem_DSPACE.mpr ⟨g, mem_DSPACE_iff.mpr
        ⟨c, K, fun x ↦ timeFn x.length, decidableInTimeAndSpace_iff.mpr
          ⟨f, ⟨k, State, hfin, tm, fun x ↦ ?_⟩, hf⟩⟩⟩
      obtain ⟨m, hm, hmS⟩ := haltsInSpaceBool_eq_true_iff.mp (hK x)
      refine ⟨(htm x).1, (htm x).2.1, fun π ↦ ?_⟩
      change MultiTapeNTM.RunPath.space π.toRunPath ≤ _
      rw [π.eq_ofDeterministic]
      change (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) π.time).space ≤ _
      rw [← simSpace_desc eS eBit tm x π.time]
      rcases le_or_gt π.time m with hjm | hmj
      · exact (simSpace_mono d (x.map eBit) hjm).trans hmS
      · exact (simSpace_eq_of_halted hmj.le (mem_tmHaltingSteps_iff.mp hm).1) ▸ hmS
  have hParity : ParityP encBits = ParityTIME encBits t := by
    ext A; simp only [mem_ParityP_iff_exists_SharpP, ParityTIME, Set.mem_ofPred_eq, hSharpP]
  have hParityOp : ParityP encBits = ParityOp encBits (DTIME (encPair encBits encBits) t) := by
    rw [← hPpair]; rfl
  have hMod : ∀ k : ℕ, ModP k encBits = ModTIME k encBits t := fun k ↦ by
    ext A; simp only [ModP, ModTIME, Set.mem_ofPred_eq, hSharpP]
  have hcoMod : ∀ k : ℕ, coModP k encBits = compl ⁻¹' ModTIME k encBits t := fun k ↦ by
    ext A; change Aᶜ ∈ ModP k encBits ↔ Aᶜ ∈ ModTIME k encBits t; rw [hMod k]
  have hSigma : ∀ k : ℕ, SigmaP k encBits = cslibSigmaTIME k encBits t := fun k ↦ by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_SigmaP_iff_exists_mem_cslibSigmaTIME.mp hA
      obtain ⟨C, hC⟩ := hmul d
      exact cslibAltTIME_mono_of_le_mul_add hC hd
    · obtain ⟨ps, V, c₁, c₂, s, m, State, hfin, tm, hlen, hver, -, hall⟩ := hA
      have hdt : {x | V x = true} ∈ DTIME (encPair encBits encBits) t :=
        ⟨c₁, c₂, s, decidableInTimeAndSpace_iff.mpr
          ⟨V, ⟨m, State, hfin, tm, hall⟩, fun _ ↦ Iff.rfl⟩⟩
      rw [← hPpair] at hdt
      obtain ⟨V', hV', hiff⟩ := hdt
      have heq : V' = V := funext fun x ↦ Bool.eq_iff_iff.mpr (hiff x).symm
      exact ⟨ps, V, hlen, heq ▸ hV', hver⟩
  have hPi : ∀ k : ℕ, PiP k encBits = cslibPiTIME k encBits t := fun k ↦ by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_PiP_iff_exists_mem_cslibPiTIME.mp hA
      obtain ⟨C, hC⟩ := hmul d
      exact cslibAltTIME_mono_of_le_mul_add hC hd
    · obtain ⟨ps, V, c₁, c₂, s, m, State, hfin, tm, hlen, hver, -, hall⟩ := hA
      have hdt : {x | V x = true} ∈ DTIME (encPair encBits encBits) t :=
        ⟨c₁, c₂, s, decidableInTimeAndSpace_iff.mpr
          ⟨V, ⟨m, State, hfin, tm, hall⟩, fun _ ↦ Iff.rfl⟩⟩
      rw [← hPpair] at hdt
      obtain ⟨V', hV', hiff⟩ := hdt
      have heq : V' = V := funext fun x ↦ Bool.eq_iff_iff.mpr (hiff x).symm
      exact ⟨ps, V, hlen, heq ▸ hV', hver⟩
  have hAP : AP encBits = ATIME encBits t := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨d, hd⟩ := mem_AP_iff_exists_mem_ATIME.mp hA
      exact ATIME_mono_of_eventually_le (hdom d) hd
    · obtain ⟨c₁, c₂, k, State, hfin, atm, hdec⟩ := hA
      obtain ⟨g, c, K, hK⟩ := hNTM_collapse atm.toPTM.toNTM c₁ c₂ fun x ↦ (hdec x).1
      exact mem_AP_iff_exists_mem_ATIME.mpr
        ⟨g, c, K, k, State, hfin, atm, fun x ↦ ⟨hK x, (hdec x).2⟩⟩
  exact ⟨hP, hPpair, hNP, hcoNP, hPP, hBPP, hBPOp, hRP, hcoRP, hUP, hcoUP, hPSPACE,
    hSharpP, hParity, hParityOp, hMod, hcoMod, hSigma, hPi, hAP⟩

/-- **Corollary A (full simultaneous multi-tape Turing-machine and `Cslib.Complexity` form)**
(`\label{cor:maincor}`, lines 501--521): there exists a *single* total computable, non-decreasing
function `t : ℕ → ℕ` dominating every polynomial `n^d` almost everywhere such that all fifteen
clauses (i)--(xv) of Corollary A hold simultaneously for *both* the upstream `Cslib.Complexity`
binary multi-tape Turing-machine complexity classes (plus `#P = #TIME(t)`, `⊕P = ⊕TIME(t)`,
`AP = ATIME(t)`, `BPP = BP · DTIME(t)`, and `⊕P = ⊕ · DTIME(t)`) *and* Fox–Karamchedu's
Blum-operator complexity classes on the genuine multi-tape Turing-machine Blum measures
`tmTimeMeasure` and `tmSpaceMeasure`. -/
theorem corollary_A :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ d : ℕ, (fun n ↦ n ^ d) ≤ᶠ[atTop] t) ∧
      -- Clauses (i)--(xiv) and extensions on upstream `Cslib.Complexity` (`encBits`):
      P encBits = DTIME encBits t ∧
      NP encBits = NTIME encBits t ∧
      coNP encBits = compl ⁻¹' NTIME encBits t ∧
      PP encBits = PPTIME encBits t ∧
      BPP encBits = BPTIME encBits t ∧
      BPP encBits = BPOp encBits (DTIME (encPair encBits encBits) t) ∧
      RP encBits = cslibRTIME encBits t ∧
      coRP encBits = compl ⁻¹' cslibRTIME encBits t ∧
      UP encBits = cslibUTIME encBits t ∧
      coUP encBits = compl ⁻¹' cslibUTIME encBits t ∧
      PSPACE encBits = DSPACE encBits t ∧
      SharpP encBits = SharpTIME encBits t ∧
      ParityP encBits = ParityTIME encBits t ∧
      ParityP encBits = ParityOp encBits (DTIME (encPair encBits encBits) t) ∧
      (∀ k : ℕ, ModP k encBits = ModTIME k encBits t) ∧
      (∀ k : ℕ, coModP k encBits = compl ⁻¹' ModTIME k encBits t) ∧
      (∀ k : ℕ, SigmaP k encBits = cslibSigmaTIME k encBits t) ∧
      (∀ k : ℕ, PiP k encBits = cslibPiTIME k encBits t) ∧
      AP encBits = ATIME encBits t ∧
      -- Clauses (i)--(xv) simultaneously on Fox–Karamchedu's TM Blum classes:
      tmP = tmDTIME t ∧
      tmNP = tmNTIME t ∧
      tmCoNP = tmCoNTIME t ∧
      tmPP = tmPTIME t ∧
      tmBPP = tmBPTIME t ∧
      tmRP = tmRTIME t ∧
      tmCoRP = tmCoRTIME t ∧
      tmUP = tmUTIME t ∧
      tmCoUP = tmCoUTIME t ∧
      tmPSPACE = tmDSPACE t ∧
      tmParityP = tmParityTIME t ∧
      tmCoParityP = tmCoParityTIME t ∧
      (∀ k : ℕ, tmModP k = tmModTIME k t) ∧
      (∀ k : ℕ, tmCoModP k = tmCoModTIME k t) ∧
      (∀ k : ℕ, tmSigmaP k = tmSigmaTIME k t) ∧
      (∀ k : ℕ, tmPiP k = tmPiTIME k t) ∧
      (∀ ω : WitnessCriterion,
        witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection ω t =
          ⋃ d : ℕ, witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection ω
            (polyCollection d)) := by
  let φs : Fin 2 → AcceptableNumbering Bool := fun _ ↦ tmWordNumbering
  let Φs : (i : Fin 2) → WordBlumMeasure (φs i) :=
    Fin.cases tmTimeMeasure (fun _ ↦ tmSpaceMeasure)
  obtain ⟨t₁, ht₁_comp, ht₁_mono, ht₁_dom, ht₁_eq⟩ :=
    main_union_theorem (stdWordPairing Bool) Φs isAcceptableCollection_polyCollection
  obtain ⟨t₂, ht₂_comp, ht₂_mono, ht₂_dom, h0, h1, h2, h3⟩ := exists_cslib_raw_bound
  let t : ℕ → ℕ := fun n ↦ min (t₁ n) (t₂ n)
  have ht_comp : Computable t := Primrec.nat_min.to_comp.comp ht₁_comp ht₂_comp
  have ht_mono : Monotone t := fun _ _ h ↦ min_le_min (ht₁_mono h) (ht₂_mono h)
  have ht_dom : ∀ d : ℕ, polyCollection d ≤ᶠ[atTop] t := fun d ↦
    ((ht₁_dom d).and (ht₂_dom d)).mono fun _ ⟨ha, hb⟩ ↦ le_min ha hb
  have ht_pow : ∀ d : ℕ, (fun n ↦ n ^ d) ≤ᶠ[atTop] t := fun d ↦ by
    simpa [funext (polyCollection_apply d)] using ht_dom d
  obtain ⟨hP, -, hNP, hcoNP, hPP, hBPP, hBPOp, hRP, hcoRP, hUP, hcoUP, hPSPACE,
      hSharpP, hParity, hParityOp, hMod, hcoMod, hSigma, hPi, hAP⟩ :=
    all_cslib_identities_of_le (fun _ ↦ min_le_right _ _) ht_pow (fun _ ↦ rfl) h0 h1 h2 h3
  have hle₁ : t ≤ᶠ[atTop] t₁ := Eventually.of_forall fun _ ↦ min_le_left _ _
  have hwit (ω : WitnessCriterion) :
      witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection ω t =
        ⋃ d : ℕ, witnessBlumClass (stdWordPairing Bool) tmTimeMeasure polyCollection ω
          (polyCollection d) :=
    Set.Subset.antisymm ((ht₁_eq 0 0 ω).2.2.2 ▸ witnessBlumClass_mono hle₁)
      (Set.iUnion_subset fun d ↦ witnessBlumClass_mono (ht_dom d))
  have hsig (k : ℕ) : tmSigmaP k = tmSigmaTIME k t :=
    (Set.Subset.antisymm ((ht₁_eq 0 k existsCriterion).2.1 ▸ sigmaBlumClass_mono hle₁)
      (Set.iUnion_subset fun d ↦ sigmaBlumClass_mono (ht_dom d))).symm
  have hpi (k : ℕ) : tmPiP k = tmPiTIME k t :=
    (Set.Subset.antisymm ((ht₁_eq 0 k existsCriterion).2.2.1 ▸ piBlumClass_mono hle₁)
      (Set.iUnion_subset fun d ↦ piBlumClass_mono (ht_dom d))).symm
  have htmP : tmP = tmDTIME t :=
    (Set.Subset.antisymm ((ht₁_eq 0 0 existsCriterion).1 ▸ tmTimeMeasure.langClass_mono hle₁)
      (Set.iUnion_subset fun d ↦ tmTimeMeasure.langClass_mono (ht_dom d))).symm
  have htmS : tmPSPACE = tmDSPACE t :=
    (Set.Subset.antisymm ((ht₁_eq 1 0 existsCriterion).1 ▸ tmSpaceMeasure.langClass_mono hle₁)
      (Set.iUnion_subset fun d ↦ tmSpaceMeasure.langClass_mono (ht_dom d))).symm
  exact ⟨t, ht_comp, ht_mono, ht_pow,
    hP, hNP, hcoNP, hPP, hBPP, hBPOp, hRP, hcoRP, hUP, hcoUP, hPSPACE,
    hSharpP, hParity, hParityOp, hMod, hcoMod, hSigma, hPi, hAP,
    htmP, (hwit existsCriterion).symm, (hwit (forallCriterion Bool)).symm,
    (hwit (ppCriterion Bool)).symm, (hwit (bpCriterion Bool)).symm,
    (hwit (rpCriterion Bool)).symm, (hwit (coRpCriterion Bool)).symm,
    (hwit upCriterion).symm, (hwit (coUpCriterion Bool)).symm, htmS,
    (hwit parityCriterion).symm, (hwit coParityCriterion).symm,
    fun k ↦ (hwit (modCriterion k)).symm, fun k ↦ (hwit (coModCriterion k)).symm,
    hsig, hpi, hwit⟩

/-- **Corollary 2.4** (`\label{cor:intcorollary}`, lines 294--302): there exists a total
computable, non-decreasing function `t : ℕ → ℕ` dominating every polynomial `n^d` almost everywhere
such that simultaneously (i) `P = DTIME(t)`, (ii) `NP = NTIME(t)`, and (iii) `PSPACE = DSPACE(t)`
(both on upstream `Cslib.Complexity` and on the Turing-machine Blum classes `tmDTIME`, `tmNTIME`,
`tmDSPACE`). -/
theorem corollary_2_4 :
    ∃ t : ℕ → ℕ, Computable t ∧ Monotone t ∧ (∀ d : ℕ, (fun n ↦ n ^ d) ≤ᶠ[atTop] t) ∧
      P encBits = DTIME encBits t ∧ NP encBits = NTIME encBits t ∧
      PSPACE encBits = DSPACE encBits t ∧
      tmP = tmDTIME t ∧ tmNP = tmNTIME t ∧ tmPSPACE = tmDSPACE t := by
  obtain ⟨t, hcomp, hmono, hdom, hP, hNP, -, -, -, -, -, -, -, -, hPS, -, -, -, -, -, -, -, -,
    htP, htNP, -, -, -, -, -, -, -, htPS, -⟩ := corollary_A
  exact ⟨t, hcomp, hmono, hdom, hP, hNP, hPS, htP, htNP, htPS⟩

/-- **Corollary 2.2** (`\label{cor:intcorollary1}`, lines 266--274): there exist total computable,
non-decreasing functions `t₁, t₂, t₃ : ℕ → ℕ` such that (i) `P = DTIME(t₁)`, (ii) `NP =
NTIME(t₂)`, and (iii) `PSPACE = DSPACE(t₃)`. -/
theorem corollary_2_2 :
    ∃ t₁ t₂ t₃ : ℕ → ℕ,
      Computable t₁ ∧ Monotone t₁ ∧ Computable t₂ ∧ Monotone t₂ ∧ Computable t₃ ∧ Monotone t₃ ∧
      P encBits = DTIME encBits t₁ ∧ NP encBits = NTIME encBits t₂ ∧
      PSPACE encBits = DSPACE encBits t₃ ∧
      tmP = tmDTIME t₁ ∧ tmNP = tmNTIME t₂ ∧ tmPSPACE = tmDSPACE t₃ := by
  obtain ⟨t, hcomp, hmono, -, hP, hNP, hPS, htP, htNP, htPS⟩ := corollary_2_4
  exact ⟨t, t, t, hcomp, hmono, hcomp, hmono, hcomp, hmono, hP, hNP, hPS, htP, htNP, htPS⟩

/-! ### Part 4: Bridge `P encBits = tmP` and concrete intended-domain non-vacuity -/

/-- Every language in upstream `Cslib.Complexity.P encBits` belongs to the multi-tape
Turing-machine Blum polynomial-time language class `tmP`, and conversely (`P encBits = tmP`). -/
theorem P_encBits_subset_tmP : P encBits ⊆ tmP := fun A hA ↦ by
  obtain ⟨d, c₁, c₂, _, hdec⟩ := mem_P_iff_exists_mem_DTIME.mp hA
  obtain ⟨f, ⟨_, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  cases nonempty_fintype State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine Set.mem_iUnion.mpr ⟨d + 1, tmTimeMeasure.mem_langClass_iff.mpr
    ⟨Encodable.encode (desc eS eBit tm), fun x ↦ ?_, ?_⟩⟩
  · rw [mem_tmWordNumbering_desc_iff]
    have hfx : [f x] = charFun A x := by
      by_cases hx : x ∈ A
      · rw [charFun_of_mem hx, stdSym1_bool, (hf x).mp hx]
      · rw [charFun_of_notMem hx, stdSym0_bool,
          Bool.eq_false_iff.mpr fun ht ↦ hx ((hf x).mpr ht)]
    change tm.Computes x (charFun A x)
    rw [← hfx]
    exact (htm x).1
  · have hev : ∀ᶠ n in atTop, c₁ * n ^ d + c₂ ≤ polyCollection (d + 1) n :=
      eventually_mul_pow_add_le_polyCollection c₁ c₂ d
    refine (eventually_cofinite_of_eventually_atTop_length (α := Bool) hev).mono fun x hx ↦
      exists_cost_tmTimeMeasure_le_iff.mpr ?_
    rw [descOfCode_encode, simulate_desc, Option.isNone_iff_eq_none]
    exact det_halted_of_runsInTime tm x _ ((htm x).2.1.mono hx)

/-- Every language in upstream `Cslib.Complexity.P encBits` belongs to the multi-tape
Turing-machine Blum polynomial-space language class `tmPSPACE`. -/
theorem P_encBits_subset_tmPSPACE : P encBits ⊆ tmPSPACE := fun A hA ↦ by
  obtain ⟨d, c₁, c₂, _, hdec⟩ := mem_P_iff_exists_mem_DTIME.mp hA
  obtain ⟨f, ⟨m, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  cases nonempty_fintype State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let descTM := desc eS eBit tm
  refine Set.mem_iUnion.mpr ⟨d + 1, tmSpaceMeasure.mem_langClass_iff.mpr
    ⟨Encodable.encode descTM, fun x ↦ ?_, ?_⟩⟩
  · rw [mem_tmWordNumbering_desc_iff]
    have hfx : [f x] = charFun A x := by
      by_cases hx : x ∈ A
      · rw [charFun_of_mem hx, stdSym1_bool, (hf x).mp hx]
      · rw [charFun_of_notMem hx, stdSym0_bool,
          Bool.eq_false_iff.mpr fun ht ↦ hx ((hf x).mpr ht)]
    change tm.Computes x (charFun A x)
    rw [← hfx]
    exact (htm x).1
  · have hev : ∀ᶠ n in atTop, (m * c₁) * n ^ d + m * (c₂ + 1) ≤ polyCollection (d + 1) n :=
      eventually_mul_pow_add_le_polyCollection (m * c₁) (m * (c₂ + 1)) d
    refine (eventually_cofinite_of_eventually_atTop_length (α := Bool) hev).mono fun x hx ↦ ?_
    rw [exists_cost_tmSpaceMeasure_le_iff, descOfCode_encode]
    have hsim : (simulate descTM (x.map eBit) (c₁ * x.length ^ d + c₂)).2 = true := by
      rw [simulate_desc, Option.isNone_iff_eq_none]
      exact det_halted_of_runsInTime tm x _ (htm x).2.1
    obtain ⟨u, hu, hule⟩ := exists_tmHaltingSteps_le_iff.mpr hsim
    refine haltsInSpaceBool_eq_true_iff.mpr ⟨u, hu, ?_⟩
    rw [simSpace_desc]
    let π := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) u
    have hsp : π.space ≤ m * (u + 1) := by
      have hcard : ∀ i : Fin m, (π.visitedByTapeHead i).card ≤ u + 1 := fun i ↦ by
        refine (Finset.card_le_card (t := (Finset.range (u + 1)).image
          fun j ↦ (tm.runFrom (tm.initCfg x) j).workTapePos i) fun z hz ↦ ?_).trans
          (Finset.card_image_le.trans (by simp))
        obtain ⟨j, hj, rfl⟩ := (MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic).mp hz
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      simpa [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcard i
    refine (hsp.trans (Nat.mul_le_mul_left m (Nat.succ_le_succ hule))).trans ?_
    calc m * (c₁ * x.length ^ d + c₂ + 1) = (m * c₁) * x.length ^ d + m * (c₂ + 1) := by ring
      _ ≤ polyCollection (d + 1) x.length := hx

private def pairFirstHeadStep : Fin 8 → Bool → Fin 8
  | 0, false => 1 | 0, true => 3
  | 1, false => 2 | 1, true => 5
  | 2, false => 4 | 2, true => 3
  | 3, true => 2 | 3, false => 5
  | 4, false => 2 | 4, true => 6
  | 6, true => 7 | 6, false => 5
  | 5, _ => 5 | 7, _ => 7

private def encFin8 : Fin 8 ↪ List Bool where
  toFun s := [s.1.testBit 0, s.1.testBit 1, s.1.testBit 2]
  inj' := by decide

private lemma foldl_pairFirstHeadStep_pair (x y : List Bool) :
    ((stdWordPairing Bool).pair x y).foldl pairFirstHeadStep 0 = 7 ↔ x.head? = some true := by
  have hs5 : ∀ u : List Bool, u.foldl pairFirstHeadStep 5 = 5 := fun u ↦ by
    induction u with | nil => rfl | cons b u ih => exact ih
  have hs7 : ∀ u : List Bool, u.foldl pairFirstHeadStep 7 = 7 := fun u ↦ by
    induction u with | nil => rfl | cons b u ih => exact ih
  have hhdr : ∀ (bs : List Bool) (u : List Bool),
      (bs.foldr (fun b acc ↦ cond b (true :: true :: acc) (false :: false :: acc))
        (false :: true :: u)).foldl pairFirstHeadStep 2 = u.foldl pairFirstHeadStep 6 :=
          fun bs u ↦ by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> exact ih
  have hfa : ∀ (bs u : List Bool),
      bs.foldr (fun b acc ↦ cond b (true :: true :: acc) (false :: false :: acc))
        [false, true] ++ u =
      bs.foldr (fun b acc ↦ cond b (true :: true :: acc) (false :: false :: acc))
        (false :: true :: u) := fun bs u ↦ by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases b <;>
        (dsimp only [List.foldr_cons, Bool.cond_true, Bool.cond_false, List.cons_append]; rw [ih])
  rw [stdWordPairing_pair_bool, hfa]
  rcases x with _ | ⟨bx, xs⟩
  · change (false :: true :: y).foldl pairFirstHeadStep 0 = 7 ↔ _
    simp [List.foldl_cons, pairFirstHeadStep, hs5]
  · rcases hb : Nat.bits (bx :: xs).length with _ | ⟨c, cs⟩
    · have hsz : (bx :: xs).length.size = 0 := by rw [← Nat.size_eq_bits_len, hb, List.length_nil]
      exact absurd (Nat.size_eq_zero.mp hsz) (by simp)
    · cases c <;>
        simp only [List.foldr_cons, Bool.cond_true, Bool.cond_false, List.cons_append,
          List.foldl_cons, pairFirstHeadStep, hhdr] <;>
        cases bx <;> simp [hs5, hs7]

/-- Non-degenerate binary language `{x ∈ {0, 1}* ∣ x begins with 1}`, which is neither `∅` nor
`Set.univ`. -/
def startsWithTrueLang : Set (List Bool) := {x | x.head? = some true}

/-- Joint intended-domain non-vacuity for **Corollary A** and **Theorem A**: for the simultaneous
union bound `t : ℕ → ℕ` of `corollary_A`, the non-degenerate binary language `startsWithTrueLang`
(`∅ ⊂ startsWithTrueLang ⊂ {0, 1}*`) lies simultaneously inside `DTIME encBits t`, `NTIME encBits
t`, `BPTIME encBits t`, `PPTIME encBits t`, `cslibUTIME encBits t`, `DSPACE encBits t`, `ParityTIME
encBits t`, `ModTIME (k + 2) encBits t`, `tmDTIME t`, `tmDSPACE t`, `tmNTIME t`, and
`tmSigmaTIME 1 t`. -/
theorem corollary_A_nonvacuous :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      [true] ∈ startsWithTrueLang ∧
      [false] ∉ startsWithTrueLang ∧
      startsWithTrueLang ∈ DTIME encBits t ∧
      startsWithTrueLang ∈ NTIME encBits t ∧
      startsWithTrueLang ∈ BPTIME encBits t ∧
      startsWithTrueLang ∈ PPTIME encBits t ∧
      startsWithTrueLang ∈ cslibUTIME encBits t ∧
      startsWithTrueLang ∈ DSPACE encBits t ∧
      startsWithTrueLang ∈ ParityTIME encBits t ∧
      (∀ k : ℕ, startsWithTrueLang ∈ ModTIME (k + 2) encBits t) ∧
      startsWithTrueLang ∈ tmDTIME t ∧
      startsWithTrueLang ∈ tmDSPACE t ∧
      startsWithTrueLang ∈ tmNTIME t ∧
      startsWithTrueLang ∈ tmSigmaTIME 1 t := by
  obtain ⟨t, ht_comp, ht_mono, ht_pow,
    hP, hNP, -, _, hBPP, -, -, -, hUP, -, hPSPACE, -, hParity, -, hMod, -, -, -, -,
    htmP, -, -, -, -, -, -, -, -, htmPS, -, -, -, -, -, -, -⟩ := corollary_A
  have hmemP : startsWithTrueLang ∈ P encBits :=
    ⟨fun x ↦ x[0]?.getD false,
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.bitsGetElem? ComputableInPolyTime.id'
          (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const false),
      fun x ↦ by rcases x with _ | ⟨_ | _, _⟩ <;> simp [startsWithTrueLang]⟩
  have hmemUP : startsWithTrueLang ∈ UP encBits := P_subset_UP hmemP
  have hmemBT : startsWithTrueLang ∈ BPTIME encBits t := hBPP ▸ P_subset_BPP hmemP
  have hdfa_poly : ComputableInPolyTime
      (fun z : List Bool ↦ z.foldl pairFirstHeadStep 0 == 7) encBits encBool := by
    have hfold : ComputableInPolyTime (fun z : List Bool ↦ z.foldl pairFirstHeadStep 0)
        encBits encFin8 :=
      ComputableInPolyTime.foldl' (encA := encBool) ComputableInPolyTime.id'
        (ComputableInPolyTime.const (0 : Fin 8))
        (ComputableInPolyTime.of_finite fun p : Fin 8 × Bool ↦ pairFirstHeadStep p.1 p.2)
        (.const 3) (fun _ _ _ ↦ by simp [encFin8])
    exact (ComputableInPolyTime.of_finite (fun s : Fin 8 ↦ s == 7)).comp hfold
  have hL'_dt : {z : List Bool | z.foldl pairFirstHeadStep 0 = 7} ∈ tmDTIME t :=
    htmP ▸ P_encBits_subset_tmP ⟨_, hdfa_poly, fun z ↦ by simp⟩
  have hsub : startsWithTrueLang ∈ sigmaOp (stdWordPairing Bool) polyCollection 1 (tmDTIME t) := by
    refine mem_sigmaOp_iff.mpr ⟨fun _ ↦ 0, _, hL'_dt, fun x ↦ ?_⟩
    rw [altQuant_true_succ]
    simp only [altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero, polyCollection_zero,
      charFun_eq_true_iff, Set.mem_ofPred_eq, foldl_pairFirstHeadStep_pair, startsWithTrueLang]
    exact ⟨fun hx ↦ ⟨[false], rfl, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  have hm2 := main_lemma_two (stdWordPairing Bool)
    (φs := fun _ : Fin 1 ↦ tmWordNumbering) (fun _ : Fin 1 ↦ tmTimeMeasure)
    isAcceptableCollection_polyCollection ht_mono
    (fun d ↦ by simpa [funext (polyCollection_apply d)] using ht_pow d)
    (fun _ ↦ htmP.symm) 0 1 existsCriterion
  have htmSig_mem : startsWithTrueLang ∈ tmSigmaTIME 1 t := by
    change startsWithTrueLang ∈ sigmaBlumClass _ _ _ 1 t
    rw [← hm2.2.1]; exact hsub
  have htmNT_mem : startsWithTrueLang ∈ tmNTIME t := by
    change startsWithTrueLang ∈ witnessBlumClass _ _ _ existsCriterion t
    rw [← hm2.2.2.2, witnessOp_existsCriterion_eq_sigmaOp_one]; exact hsub
  exact ⟨t, ht_comp, ht_mono, rfl, by simp [startsWithTrueLang],
    hP ▸ hmemP, hNP ▸ UP_subset_NP hmemUP, hmemBT, BPTIME_subset_PPTIME hmemBT,
    hUP ▸ hmemUP, hPSPACE ▸ P_subset_PSPACE hmemP, hParity ▸ UP_subset_ParityP hmemUP,
    fun k ↦ hMod (k + 2) ▸ P_subset_ModP (by omega) hmemP,
    htmP ▸ P_encBits_subset_tmP hmemP, htmPS ▸ P_encBits_subset_tmPSPACE hmemP,
    htmNT_mem, htmSig_mem⟩

end Papers.arxiv_2406_08600
