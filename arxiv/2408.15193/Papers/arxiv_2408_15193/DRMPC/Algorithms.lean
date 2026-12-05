module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.SISDP.ValueEquality
public import Papers.arxiv_2408_15193.DRMPC.CorollaryAndTightness

/-!
# Global Maximization Algorithms for SI-SDP and DRMPC

Formalizes Algorithm `\ref{alg:mtns:sisdp}` (`Problem_Setup.tex`, lines 130–162), Algorithm
`\ref{alg:mtns:sabaro}` (`Main_Results.tex`, lines 200–233), and Remark
`\ref{rem:comparision_alg_1_and_alg_2}` (`Main_Results.tex`, lines 235–237) of Das, Ganguly,
Aravind, and Chatterjee (`arXiv:2408.15193`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Unified sample-based global maximization loop (`SamplingAlgState`, `samplingAlgRun`)**:
   captures the shared outer loop updating the running maximum value and candidate minimizer
   while the stopping criterion `SC k ≤ τ` holds.
2. **Algorithm `\ref{alg:mtns:sisdp}` (`SISDPAlgState`, `sisdpAlgStep`, `sisdpAlgRun`)**:
   monotonicity of `\mathcal{G}_{\max}` (`sisdpAlgRun_gMax_mono`), soundness upper bound
   `\mathcal{G}_{\max} ≤ y^*` (`sisdpAlgRun_gMax_le_sisdpOptVal`), and exact attainment of
   `sisdpOptVal` upon sampling a maximizer from Theorem `\ref{thrm:mtns:value_func_equality}`
   (`sisdpAlgRun_optimal_of_hits_opt`).
3. **Algorithm `\ref{alg:mtns:sabaro}` (`DRMPCAlgState`, `drmpcAlgStep`, `drmpcAlgRun`)**:
   monotonicity of `\overline{\mathcal{G}}_{\max}` (`drmpcAlgRun_gBarMax_mono`), soundness
   upper bound `\overline{\mathcal{G}}_{\max} ≤ J_N^*(x_0)`
   (`drmpcAlgRun_gBarMax_le_drmpcSISDPValue`), and exact attainment upon sampling
   `worstCaseCovTuple` (`drmpcAlgRun_optimal_of_hits_worstCase`).
4. **Specialization remark (`\ref{rem:comparision_alg_1_and_alg_2}`)**:
   `sisdpAlgRun_eq_samplingAlgRun` and `drmpcAlgRun_eq_samplingAlgRun` show both algorithms
   instantiate the same sample-and-solve maximization architecture on their respective
   semi-infinite parameter spaces.

## Main declarations

- `Papers.«arxiv-2408.15193».SamplingAlgState`, `Papers.«arxiv-2408.15193».samplingAlgRun`.
- `Papers.«arxiv-2408.15193».SISDPAlgState`, `Papers.«arxiv-2408.15193».sisdpAlgStep`,
  `Papers.«arxiv-2408.15193».sisdpAlgRun`, `Papers.«arxiv-2408.15193».sisdpAlgRun_gMax_mono`,
  `Papers.«arxiv-2408.15193».sisdpAlgRun_gMax_le_sisdpOptVal`,
  `Papers.«arxiv-2408.15193».sisdpAlgRun_optimal_of_hits_opt`.
- `Papers.«arxiv-2408.15193».DRMPCAlgState`, `Papers.«arxiv-2408.15193».drmpcAlgStep`,
  `Papers.«arxiv-2408.15193».drmpcAlgRun`, `Papers.«arxiv-2408.15193».drmpcAlgRun_gBarMax_mono`,
  `Papers.«arxiv-2408.15193».drmpcAlgRun_gBarMax_le_drmpcSISDPValue`,
  `Papers.«arxiv-2408.15193».drmpcAlgRun_optimal_of_hits_worstCase`.

## Source correspondence

- `Problem_Setup.tex`, Section 2.2: Algorithm `\ref{alg:mtns:sisdp}` (lines 130–162).
- `Main_Results.tex`, Section 3.3: Algorithm `\ref{alg:mtns:sabaro}` (lines 200–233) and
  Remark `\ref{rem:comparision_alg_1_and_alg_2}` (lines 235–237).
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open Set
open scoped Matrix RealInnerProductSpace

/-! ### Unified Sample-Based Global Maximization Loop -/

section GenericSamplingLoop

/-- Generic iteration state for sample-and-solve global maximization of a relaxed value function
`valFn : Sample → EReal` with recovered primal candidate in `Sol`. -/
@[ext]
structure SamplingAlgState (Sample Sol : Type*) where
  /-- Current iteration index `k`. -/
  step : ℕ
  /-- Current sampled parameter tuple. -/
  sampleCurr : Sample
  /-- Running maximum relaxed value. -/
  valMax : EReal
  /-- Best recovered primal candidate corresponding to `valMax`. -/
  solBest : Option Sol

/-- Single update step of the sample-and-solve maximization loop. -/
noncomputable def samplingAlgStep {Sample Sol : Type*} (valFn : Sample → EReal)
    (st : SamplingAlgState Sample Sol) (sampleNext : Sample) (solNext : Option Sol) :
    SamplingAlgState Sample Sol :=
  let v := valFn sampleNext
  if st.valMax ≤ v then
    { step := st.step + 1, sampleCurr := sampleNext, valMax := v, solBest := solNext }
  else
    { step := st.step + 1, sampleCurr := sampleNext, valMax := st.valMax, solBest := st.solBest }

lemma samplingAlgStep_step {Sample Sol : Type*} (valFn : Sample → EReal)
    (st : SamplingAlgState Sample Sol) (sampleNext : Sample) (solNext : Option Sol) :
    (samplingAlgStep valFn st sampleNext solNext).step = st.step + 1 := by
  dsimp only [samplingAlgStep]
  split_ifs <;> rfl

lemma samplingAlgStep_valMax_mono {Sample Sol : Type*} (valFn : Sample → EReal)
    (st : SamplingAlgState Sample Sol) (sampleNext : Sample) (solNext : Option Sol) :
    st.valMax ≤ (samplingAlgStep valFn st sampleNext solNext).valMax := by
  dsimp only [samplingAlgStep]
  split_ifs with h
  · exact h
  · exact le_rfl

lemma samplingAlgStep_valFn_le_valMax {Sample Sol : Type*} (valFn : Sample → EReal)
    (st : SamplingAlgState Sample Sol) (sampleNext : Sample) (solNext : Option Sol) :
    valFn sampleNext ≤ (samplingAlgStep valFn st sampleNext solNext).valMax := by
  dsimp only [samplingAlgStep]
  split_ifs with h
  · exact le_rfl
  · exact (not_le.mp h).le

lemma samplingAlgStep_valMax_le_of {Sample Sol : Type*} (valFn : Sample → EReal)
    (st : SamplingAlgState Sample Sol) (sampleNext : Sample) (solNext : Option Sol)
    {ub : EReal} (hst : st.valMax ≤ ub) (hval : valFn sampleNext ≤ ub) :
    (samplingAlgStep valFn st sampleNext solNext).valMax ≤ ub := by
  dsimp only [samplingAlgStep]
  split_ifs
  · exact hval
  · exact hst

/-- Bounded `while SC k ≤ τ` execution of `samplingAlgStep` starting from `st`. -/
noncomputable def samplingAlgRun {Sample Sol : Type*} (valFn : Sample → EReal)
    (SC : ℕ → ℝ) (τ : ℝ) (sampleSeq : ℕ → Sample) (solSeq : ℕ → Option Sol)
    (st : SamplingAlgState Sample Sol) : ℕ → SamplingAlgState Sample Sol
  | 0 => st
  | fuel + 1 =>
      if SC st.step ≤ τ then
        samplingAlgRun valFn SC τ sampleSeq solSeq
          (samplingAlgStep valFn st (sampleSeq st.step) (solSeq st.step)) fuel
      else
        st

lemma samplingAlgRun_zero {Sample Sol : Type*} (valFn : Sample → EReal)
    (SC : ℕ → ℝ) (τ : ℝ) (sampleSeq : ℕ → Sample) (solSeq : ℕ → Option Sol)
    (st : SamplingAlgState Sample Sol) :
    samplingAlgRun valFn SC τ sampleSeq solSeq st 0 = st := rfl

lemma samplingAlgRun_valMax_mono {Sample Sol : Type*} (valFn : Sample → EReal)
    (SC : ℕ → ℝ) (τ : ℝ) (sampleSeq : ℕ → Sample) (solSeq : ℕ → Option Sol)
    (st : SamplingAlgState Sample Sol) (fuel : ℕ) :
    st.valMax ≤ (samplingAlgRun valFn SC τ sampleSeq solSeq st fuel).valMax := by
  induction fuel generalizing st with
  | zero => exact le_rfl
  | succ fuel ih =>
      dsimp only [samplingAlgRun]
      split_ifs
      · exact (samplingAlgStep_valMax_mono valFn st _ _).trans (ih _)
      · exact le_rfl

lemma samplingAlgRun_valMax_le_of {Sample Sol : Type*} (valFn : Sample → EReal)
    (SC : ℕ → ℝ) (τ : ℝ) (sampleSeq : ℕ → Sample) (solSeq : ℕ → Option Sol)
    (st : SamplingAlgState Sample Sol) (fuel : ℕ) {ub : EReal}
    (hst : st.valMax ≤ ub) (hseq : ∀ k, valFn (sampleSeq k) ≤ ub) :
    (samplingAlgRun valFn SC τ sampleSeq solSeq st fuel).valMax ≤ ub := by
  induction fuel generalizing st with
  | zero => exact hst
  | succ fuel ih =>
      dsimp only [samplingAlgRun]
      split_ifs
      · exact ih _ (samplingAlgStep_valMax_le_of valFn st _ _ hst (hseq st.step))
      · exact hst

lemma samplingAlgRun_hits_sample {Sample Sol : Type*} (valFn : Sample → EReal)
    (SC : ℕ → ℝ) (τ : ℝ) (sampleSeq : ℕ → Sample) (solSeq : ℕ → Option Sol)
    (st : SamplingAlgState Sample Sol) {j fuel : ℕ} (hjf : j < fuel)
    (hSC : ∀ i ≤ j, SC (st.step + i) ≤ τ) :
    valFn (sampleSeq (st.step + j)) ≤
      (samplingAlgRun valFn SC τ sampleSeq solSeq st fuel).valMax := by
  induction j generalizing st fuel with
  | zero =>
      cases fuel with
      | zero => exact absurd hjf (Nat.not_lt_zero 0)
      | succ fuel =>
          have hsc0 : SC st.step ≤ τ := by simpa only [Nat.add_zero] using hSC 0 (Nat.zero_le 0)
          dsimp only [samplingAlgRun]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsc0 hnot, Nat.add_zero]
          exact (samplingAlgStep_valFn_le_valMax valFn st (sampleSeq st.step)
            (solSeq st.step)).trans (samplingAlgRun_valMax_mono valFn SC τ sampleSeq solSeq _ _)
  | succ j ih =>
      cases fuel with
      | zero => exact absurd hjf (Nat.not_lt_zero _)
      | succ fuel =>
          have hsc0 : SC st.step ≤ τ := by simpa only [Nat.add_zero] using hSC 0 (Nat.zero_le _)
          dsimp only [samplingAlgRun]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsc0 hnot]
          have hstep : (samplingAlgStep valFn st (sampleSeq st.step) (solSeq st.step)).step + j =
              st.step + (j + 1) := by
            rw [samplingAlgStep_step]
            omega
          rw [← hstep]
          refine ih _ (Nat.succ_lt_succ_iff.mp hjf) fun i hi ↦ ?_
          rw [samplingAlgStep_step]
          have hsc' := hSC (i + 1) (Nat.succ_le_succ hi)
          rwa [show st.step + (i + 1) = st.step + 1 + i by omega] at hsc'

end GenericSamplingLoop

/-! ### Algorithm 1: General SI-SDP Solver (`\ref{alg:mtns:sisdp}`) -/

section Algorithm1

/-- State of Algorithm `\ref{alg:mtns:sisdp}` (`Problem_Setup.tex`, lines 135–162). -/
@[ext]
structure SISDPAlgState (n : ℕ) where
  /-- Current iteration counter `k`. -/
  step : ℕ
  /-- Current constraint sample tuple `\bar{d}^k ∈ (\mathcal{A} × K)^{\bar{N}}`. -/
  dbarCurr : Fin (nBar n) → SemiInfiniteParam n
  /-- Running maximum relaxed value `\mathcal{G}_{\max}`. -/
  gMax : EReal
  /-- Best recovered symmetric matrix candidate `\bar{s}`. -/
  sBest : Option (Matrix.SymmFrobenius (Fin n))

/-- Bridge equivalence between `SISDPAlgState n` and `SamplingAlgState`. -/
def sisdpStateToGeneric {n : ℕ} (st : SISDPAlgState n) :
    SamplingAlgState (Fin (nBar n) → SemiInfiniteParam n) (Matrix.SymmFrobenius (Fin n)) :=
  { step := st.step, sampleCurr := st.dbarCurr, valMax := st.gMax, solBest := st.sBest }

/-- Inverse bridge from `SamplingAlgState` to `SISDPAlgState n`. -/
def genericToSISDPState {n : ℕ}
    (st : SamplingAlgState (Fin (nBar n) → SemiInfiniteParam n) (Matrix.SymmFrobenius (Fin n))) :
    SISDPAlgState n :=
  { step := st.step, dbarCurr := st.sampleCurr, gMax := st.valMax, sBest := st.solBest }

/-- One iteration of Algorithm `\ref{alg:mtns:sisdp}`: evaluate `\mathcal{G}(\bar{d}^k)` and
update `\mathcal{G}_{\max}` and `\bar{s}` if `\mathcal{G}(\bar{d}^k) ≥ \mathcal{G}_{\max}`. -/
noncomputable def sisdpAlgStep {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (st : SISDPAlgState n) (dbarNext : Fin (nBar n) → SemiInfiniteParam n)
    (sNext : Option (Matrix.SymmFrobenius (Fin n))) : SISDPAlgState n :=
  genericToSISDPState (samplingAlgStep (relaxedValue n C b) (sisdpStateToGeneric st)
    dbarNext sNext)

/-- Execution of Algorithm `\ref{alg:mtns:sisdp}` while `SC k ≤ τ` up to `fuel` iterations. -/
noncomputable def sisdpAlgRun {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (dbarSeq : ℕ → Fin (nBar n) → SemiInfiniteParam n)
    (sSeq : ℕ → Option (Matrix.SymmFrobenius (Fin n)))
    (st : SISDPAlgState n) (fuel : ℕ) : SISDPAlgState n :=
  genericToSISDPState (samplingAlgRun (relaxedValue n C b) SC τ dbarSeq sSeq
    (sisdpStateToGeneric st) fuel)

lemma sisdpAlgRun_eq_samplingAlgRun {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (dbarSeq : ℕ → Fin (nBar n) → SemiInfiniteParam n)
    (sSeq : ℕ → Option (Matrix.SymmFrobenius (Fin n)))
    (st : SISDPAlgState n) (fuel : ℕ) :
    sisdpStateToGeneric (sisdpAlgRun C b SC τ dbarSeq sSeq st fuel) =
      samplingAlgRun (relaxedValue n C b) SC τ dbarSeq sSeq (sisdpStateToGeneric st) fuel := by
  rfl

/-- Running maximum `\mathcal{G}_{\max}` of Algorithm `\ref{alg:mtns:sisdp}` is monotonically
nondecreasing across iterations. -/
theorem sisdpAlgRun_gMax_mono {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (b : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (dbarSeq : ℕ → Fin (nBar n) → SemiInfiniteParam n)
    (sSeq : ℕ → Option (Matrix.SymmFrobenius (Fin n)))
    (st : SISDPAlgState n) (fuel : ℕ) :
    st.gMax ≤ (sisdpAlgRun C b SC τ dbarSeq sSeq st fuel).gMax :=
  samplingAlgRun_valMax_mono (relaxedValue n C b) SC τ dbarSeq sSeq (sisdpStateToGeneric st) fuel

/-- Every sampled iterate `dbarSeq k ∈ sampledConstraintSet n 𝒜` maintains `\mathcal{G}_{\max} ≤
sisdpOptVal n C 𝒜 b`. -/
theorem sisdpAlgRun_gMax_le_sisdpOptVal {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (b : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (dbarSeq : ℕ → Fin (nBar n) → SemiInfiniteParam n)
    (sSeq : ℕ → Option (Matrix.SymmFrobenius (Fin n)))
    (st : SISDPAlgState n) (fuel : ℕ)
    (hst : st.gMax ≤ sisdpOptVal n C 𝒜 b)
    (hmem : ∀ k, dbarSeq k ∈ sampledConstraintSet n 𝒜) :
    (sisdpAlgRun C b SC τ dbarSeq sSeq st fuel).gMax ≤ sisdpOptVal n C 𝒜 b :=
  samplingAlgRun_valMax_le_of (relaxedValue n C b) SC τ dbarSeq sSeq (sisdpStateToGeneric st) fuel
    hst fun k ↦ relaxedValue_le_sisdpOptVal (hmem k)

/-- If Algorithm `\ref{alg:mtns:sisdp}` visits a global maximizer `dbarStar` from
Theorem `\ref{thrm:mtns:value_func_equality}` before `SC k > τ` terminates the loop, then
`\mathcal{G}_{\max}` equals `sisdpOptVal n C 𝒜 b`. -/
theorem sisdpAlgRun_optimal_of_hits_opt {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (h𝒜 : IsCompact 𝒜) (h𝒜ne : 𝒜.Nonempty)
    (b : ℝ) (hstrict : IsStrictlyFeasible n 𝒜 b)
    (SC : ℕ → ℝ) (τ : ℝ) (dbarSeq : ℕ → Fin (nBar n) → SemiInfiniteParam n)
    (sSeq : ℕ → Option (Matrix.SymmFrobenius (Fin n)))
    (st : SISDPAlgState n) (fuel : ℕ)
    (hst : st.gMax ≤ sisdpOptVal n C 𝒜 b)
    (hmem : ∀ k, dbarSeq k ∈ sampledConstraintSet n 𝒜)
    (hhits : ∃ j < fuel, (∀ i ≤ j, SC (st.step + i) ≤ τ) ∧
      ∀ dbar ∈ sampledConstraintSet n 𝒜,
        relaxedValue n C b dbar ≤ relaxedValue n C b (dbarSeq (st.step + j))) :
    (sisdpAlgRun C b SC τ dbarSeq sSeq st fuel).gMax = sisdpOptVal n C 𝒜 b := by
  obtain ⟨dbarStar, hdStar, _, heq⟩ := value_func_equality C h𝒜 h𝒜ne b hstrict
  obtain ⟨j, hjf, hSC, hmax⟩ := hhits
  refine le_antisymm
    (sisdpAlgRun_gMax_le_sisdpOptVal C b SC τ dbarSeq sSeq st fuel hst hmem) ?_
  rw [heq]
  exact (hmax dbarStar hdStar).trans
    (samplingAlgRun_hits_sample (relaxedValue n C b) SC τ dbarSeq sSeq
      (sisdpStateToGeneric st) hjf hSC)

end Algorithm1

/-! ### Algorithm 2: DRMPC SI-SDP Solver (`\ref{alg:mtns:sabaro}`) and Remark 3 -/

section Algorithm2

/-- State `\bar{\Sigma}^k, \overline{\mathcal{G}}_{\max}, \bar{\beta}` of Algorithm
`\ref{alg:mtns:sabaro}` (`Main_Results.tex`, lines 200–233). -/
@[ext]
structure DRMPCAlgState (d m q N : ℕ) where
  /-- Current iteration counter `k`. -/
  step : ℕ
  /-- Current variance-sample tuple `(\Sigma_w^{1,k}, ..., \Sigma_w^{\bar{N},k})`. -/
  sigmaBarCurr : Fin (drmpcNBar d m N) → (Fin q → ℝ)
  /-- Running maximum relaxed value `\overline{\mathcal{G}}_{\max}`. -/
  gBarMax : EReal
  /-- Best recovered DRMPC SI-SDP decision tuple `\bar{\beta}`. -/
  etaBest : Option (DRMPCDecision d m N)

/-- Bridge equivalence between `DRMPCAlgState d m q N` and `SamplingAlgState`. -/
def drmpcStateToGeneric {d m q N : ℕ} (st : DRMPCAlgState d m q N) :
    SamplingAlgState (Fin (drmpcNBar d m N) → (Fin q → ℝ)) (DRMPCDecision d m N) :=
  { step := st.step, sampleCurr := st.sigmaBarCurr, valMax := st.gBarMax, solBest := st.etaBest }

/-- Inverse bridge from `SamplingAlgState` to `DRMPCAlgState d m q N`. -/
def genericToDRMPCState {d m q N : ℕ}
    (st : SamplingAlgState (Fin (drmpcNBar d m N) → (Fin q → ℝ)) (DRMPCDecision d m N)) :
    DRMPCAlgState d m q N :=
  { step := st.step, sigmaBarCurr := st.sampleCurr, gBarMax := st.valMax, etaBest := st.solBest }

/-- One iteration of Algorithm `\ref{alg:mtns:sabaro}`: evaluate
`\overline{\mathcal{G}}(\bar{\Sigma}^k; \bar{x})` and update `\overline{\mathcal{G}}_{\max}` and
`\bar{\beta}` if `\overline{\mathcal{G}}^k ≥ \overline{\mathcal{G}}_{\max}`. -/
noncomputable def drmpcAlgStep {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (st : DRMPCAlgState d m q N) (sigmaNext : Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (etaNext : Option (DRMPCDecision d m N)) : DRMPCAlgState d m q N :=
  genericToDRMPCState (samplingAlgStep (drmpcRelaxedValue N dyn obj x₀ cSA cS MF α)
    (drmpcStateToGeneric st) sigmaNext etaNext)

/-- Execution of Algorithm `\ref{alg:mtns:sabaro}` while `SC k ≤ τ` up to `fuel` iterations. -/
noncomputable def drmpcAlgRun {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (sigmaSeq : ℕ → Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (etaSeq : ℕ → Option (DRMPCDecision d m N))
    (st : DRMPCAlgState d m q N) (fuel : ℕ) : DRMPCAlgState d m q N :=
  genericToDRMPCState (samplingAlgRun (drmpcRelaxedValue N dyn obj x₀ cSA cS MF α)
    SC τ sigmaSeq etaSeq (drmpcStateToGeneric st) fuel)

/-- **Remark `\ref{rem:comparision_alg_1_and_alg_2}` specialization identity**: Algorithm
`\ref{alg:mtns:sabaro}` (`drmpcAlgRun`) is the specialization of the generic `samplingAlgRun`
architecture shared with Algorithm `\ref{alg:mtns:sisdp}` (`sisdpAlgRun`), replacing the
SI-SDP sample space `(𝒜 × K)^{nBar}` and objective `relaxedValue` by the ambiguity-parameter
tuple space `AmbiguityPosCovSet^{drmpcNBar}` and relaxed DRMPC value `drmpcRelaxedValue`
(whose epigraph form agrees with `drmpcEpigraphRelaxedValue`). -/
theorem drmpcAlgRun_eq_samplingAlgRun {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (sigmaSeq : ℕ → Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (etaSeq : ℕ → Option (DRMPCDecision d m N))
    (st : DRMPCAlgState d m q N) (fuel : ℕ) :
    drmpcStateToGeneric (drmpcAlgRun dyn obj x₀ cSA cS MF α SC τ sigmaSeq etaSeq st fuel) =
      samplingAlgRun (drmpcRelaxedValue N dyn obj x₀ cSA cS MF α)
        SC τ sigmaSeq etaSeq (drmpcStateToGeneric st) fuel := by
  rfl

/-- Running maximum `\overline{\mathcal{G}}_{\max}` of Algorithm `\ref{alg:mtns:sabaro}` is
monotonically nondecreasing across iterations. -/
theorem drmpcAlgRun_gBarMax_mono {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (sigmaSeq : ℕ → Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (etaSeq : ℕ → Option (DRMPCDecision d m N))
    (st : DRMPCAlgState d m q N) (fuel : ℕ) :
    st.gBarMax ≤ (drmpcAlgRun dyn obj x₀ cSA cS MF α SC τ sigmaSeq etaSeq st fuel).gBarMax :=
  samplingAlgRun_valMax_mono (drmpcRelaxedValue N dyn obj x₀ cSA cS MF α)
    SC τ sigmaSeq etaSeq (drmpcStateToGeneric st) fuel

/-- Every sampled covariance tuple inside `AmbiguityPosCovSet q sigmaHatW gamma` keeps
`\overline{\mathcal{G}}_{\max} ≤ drmpcSISDPValue`. -/
theorem drmpcAlgRun_gBarMax_le_drmpcSISDPValue {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (sigmaSeq : ℕ → Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (etaSeq : ℕ → Option (DRMPCDecision d m N))
    (st : DRMPCAlgState d m q N) (fuel : ℕ)
    (hst : st.gBarMax ≤ drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α)
    (hmem : ∀ k j, sigmaSeq k j ∈ AmbiguityPosCovSet q sigmaHatW gamma) :
    (drmpcAlgRun dyn obj x₀ cSA cS MF α SC τ sigmaSeq etaSeq st fuel).gBarMax ≤
      drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α :=
  samplingAlgRun_valMax_le_of (drmpcRelaxedValue N dyn obj x₀ cSA cS MF α)
    SC τ sigmaSeq etaSeq (drmpcStateToGeneric st) fuel hst
    fun k ↦ drmpcRelaxedValue_le_drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α
      (sigmaSeq k) (hmem k)

/-- Exact optimal-value attainment for Algorithm `\ref{alg:mtns:sabaro}`: if an active iterate
samples `worstCaseCovTuple q N d m sigmaHatW gamma`, then `\overline{\mathcal{G}}_{\max}` equals
`drmpcSISDPValue`. -/
theorem drmpcAlgRun_optimal_of_hits_worstCase {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (SC : ℕ → ℝ) (τ : ℝ) (sigmaSeq : ℕ → Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (etaSeq : ℕ → Option (DRMPCDecision d m N))
    (st : DRMPCAlgState d m q N) (fuel : ℕ)
    (hst : st.gBarMax ≤ drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α)
    (hmem : ∀ k j, sigmaSeq k j ∈ AmbiguityPosCovSet q sigmaHatW gamma)
    (hhits : ∃ j < fuel, (∀ i ≤ j, SC (st.step + i) ≤ τ) ∧
      sigmaSeq (st.step + j) = worstCaseCovTuple q N d m sigmaHatW gamma) :
    (drmpcAlgRun dyn obj x₀ cSA cS MF α SC τ sigmaSeq etaSeq st fuel).gBarMax =
      drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α := by
  obtain ⟨j, hjf, hSC, hwc⟩ := hhits
  refine le_antisymm
    (drmpcAlgRun_gBarMax_le_drmpcSISDPValue dyn obj sigmaHatW gamma x₀ cSA cS MF α
      SC τ sigmaSeq etaSeq st fuel hst hmem) ?_
  rw [← drmpcRelaxedValue_worstCaseCovTuple_eq N dyn obj hγ hσHat, ← hwc]
  exact samplingAlgRun_hits_sample (drmpcRelaxedValue N dyn obj x₀ cSA cS MF α)
    SC τ sigmaSeq etaSeq (drmpcStateToGeneric st) hjf hSC

end Algorithm2

end Papers.arxiv_2408_15193
