module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Papers.arxiv_2405_08623.KernelOperator
public import Papers.arxiv_2405_08623.TaylorRemainder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Heterogeneous Network Particle System, Semigroup Expectations, and Generator Taylor Expansion

Finite-`N` interacting particle system dynamics, binary indicator step embeddings in
`GraphonStateL2 S`, continuous-time Markov jump rates and exponential semigroup expectations,
Kolmogorov forward differentiation of Banach-valued observables, and the first-order Banach
generator Taylor identity for Allmeier and Gast (`arXiv:2405.08623v1`), proved under standard
Lean axioms.

## Main declarations

- **Discrete rates, intensity matrices, and finite-`N` drift**: `sampleUniRates`,
  `samplePairRates`, `discreteJumpIntensity`, `discreteTransitionRate`, `discreteUniMatrix`,
  `discretePairMatrix`, `discreteDrift`, `discreteDrift_eq_inflow_sub_outflow`,
  `stateStepL2_discreteDrift_eq_sum`, `sum_discreteDrift_eq_zero`, `discreteDriftL2`,
  `discreteDrift_eq_integral_of_mem_iocCell`.
- **Binary state representation**: `ParticleConfig`, `configIndicator`, `configStepL2`,
  `sum_configIndicator_eq_one`, `configIndicator_update`, `configStepL2_update`,
  `norm_sq_configStepL2`, `norm_configStepL2`, `eq_and_eq_of_update_eq_update`.
- **CTMC jump generator, semigroup expectation, and Taylor expansion**: `particleJumpRate`,
  `particleJumpRate_update_of_ne`, `hasNonnegOffDiag_particleJumpRate`,
  `jumpGenerator_particleJumpRate`, `jumpGenerator_configIndicator_eq_discreteDrift`,
  `particleTransitionProb`, `particleExpectation`, `expectedParticleStateL2`,
  `expectedParticleStateL2_eq_stateStepL2`, `hasDerivAt_particleExpectation`,
  `hasDerivWithinAt_particleExpectation_timeDep`, `summedTaylorRemainder`,
  `generator_taylor_expansion_configStepL2`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 2.1–2.4: `ParticleConfig`,
  `configIndicator`, `configStepL2`, `discreteJumpIntensity`, `discreteTransitionRate`,
  `discreteUniMatrix`, `discretePairMatrix`, `discreteDrift`, `discreteDriftL2`,
  `particleJumpRate`, `particleTransitionProb`, `particleExpectation`, `expectedParticleStateL2`.
- `arXiv:2405.08623v1`, Section 4.1: `sampleUniRates`, `samplePairRates`.
- `arXiv:2405.08623v1`, Appendix A.1: `hasDerivAt_particleExpectation`,
  `hasDerivWithinAt_particleExpectation_timeDep`, `summedTaylorRemainder`,
  `generator_taylor_expansion_configStepL2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set

/-! ### 1. Discrete Rate Conventions, Intensity Matrices, and Finite-`N` Drift -/

/-- Unilateral transition rates sampled on the uniform grid points `gridPoint N k` of `(0, 1]`. -/
def sampleUniRates {S : Type*} (rUni : ℝ → S → S → ℝ) (N : ℕ) : Fin N → S → S → ℝ :=
  fun k s s' ↦ rUni (gridPoint N k) s s'
/-- Definitional expansion of `sampleUniRates`. -/
theorem sampleUniRates_def {S : Type*} (rUni : ℝ → S → S → ℝ) (N : ℕ) :
    sampleUniRates rUni N = fun k s s' ↦ rUni (gridPoint N k) s s' := by rfl
/-- Pointwise evaluation of `sampleUniRates` at particle `k` and states `s, s'`. -/
@[simp, grind =] theorem sampleUniRates_apply {S : Type*} (rUni : ℝ → S → S → ℝ) (N : ℕ)
    (k : Fin N) (s s' : S) : sampleUniRates rUni N k s s' = rUni (gridPoint N k) s s' := by rfl

/-- Pairwise transition rates sampled on uniform grid pairs `(gridPoint N k, gridPoint N l)`. -/
def samplePairRates {S : Type*} (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ) :
    Fin N → Fin N → S → S → S → ℝ :=
  fun k l s s' sl ↦ rPair (gridPoint N k) (gridPoint N l) s s' sl
/-- Definitional expansion of `samplePairRates`. -/
theorem samplePairRates_def {S : Type*} (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ) :
    samplePairRates rPair N = fun k l s s' sl ↦ rPair (gridPoint N k) (gridPoint N l) s s' sl := by
  rfl
/-- Pointwise evaluation of `samplePairRates` at particles `k, l` and states `s, s', sl`. -/
@[simp, grind =] theorem samplePairRates_apply {S : Type*} (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ)
    (k l : Fin N) (s s' sl : S) :
    samplePairRates rPair N k l s s' sl = rPair (gridPoint N k) (gridPoint N l) s s' sl := by rfl

section TransitionRateAPI
variable {S : Type*} [Fintype S] {N : ℕ}
  (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
  (GN : Matrix (Fin N) (Fin N) ℝ)

/-- Per-particle state-jump intensity factor (without the occupation prefactor `X k s`). -/
def discreteJumpIntensity (X : Fin N → S → ℝ) (k : Fin N) (s s' : S) : ℝ :=
  rUniN k s s' + ∑ l : Fin N, ∑ sl : S, rPairN k l s s' sl * (GN k l / (N : ℝ)) * X l sl
/-- Definitional expansion of `discreteJumpIntensity`. -/
theorem discreteJumpIntensity_def (X : Fin N → S → ℝ) (k : Fin N) (s s' : S) :
    discreteJumpIntensity rUniN rPairN GN X k s s' =
      rUniN k s s' + ∑ l : Fin N, ∑ sl : S, rPairN k l s s' sl * (GN k l / (N : ℝ)) * X l sl := by
  rfl
/-- Total transition intensity for particle `k` jumping from `s` to `s'` in state array `X`. -/
def discreteTransitionRate (X : Fin N → S → ℝ) (k : Fin N) (s s' : S) : ℝ :=
  X k s * rUniN k s s' +
    X k s * ∑ l : Fin N, ∑ sl : S, rPairN k l s s' sl * (GN k l / (N : ℝ)) * X l sl
/-- Definitional expansion of `discreteTransitionRate`. -/
theorem discreteTransitionRate_def (X : Fin N → S → ℝ) (k : Fin N) (s s' : S) :
    discreteTransitionRate rUniN rPairN GN X k s s' =
      X k s * rUniN k s s' +
        X k s * ∑ l : Fin N, ∑ sl : S, rPairN k l s s' sl * (GN k l / (N : ℝ)) * X l sl := by
  rfl
/-- Factorization of `discreteTransitionRate` as `X k s * discreteJumpIntensity`. -/
theorem discreteTransitionRate_eq_mul_discreteJumpIntensity (X : Fin N → S → ℝ)
    (k : Fin N) (s s' : S) :
    discreteTransitionRate rUniN rPairN GN X k s s' =
      X k s * discreteJumpIntensity rUniN rPairN GN X k s s' := by
  rw [discreteTransitionRate_def, discreteJumpIntensity_def, mul_add]
/-- `discreteTransitionRate` vanishes whenever `X k s = 0`. -/
theorem discreteTransitionRate_of_eq_zero {X : Fin N → S → ℝ} {k : Fin N} {s : S}
    (hX : X k s = 0) (s' : S) : discreteTransitionRate rUniN rPairN GN X k s s' = 0 := by
  rw [discreteTransitionRate_eq_mul_discreteJumpIntensity, hX, zero_mul]
end TransitionRateAPI

private lemma stateStepL2_sum {S ι : Type*} {N : ℕ} (I : Finset ι) (f : ι → Fin N → S → ℝ) :
    stateStepL2 (∑ i ∈ I, f i) = ∑ i ∈ I, stateStepL2 (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.sum_insert hi, stateStepL2_add, ih, Finset.sum_insert hi]

private lemma sum_ite_diag_sub_outflow {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (r : S → S → ℝ) (s : S) :
    (∑ s' : S, (if s' = s then -∑ st ∈ Finset.univ.erase s, r s st else r s' s) * w s') =
      ∑ s' : S, (w s' * r s' s - w s * r s s') := by
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp only [↓reduceIte, sub_self, zero_add]
  have hrest : (∑ s' ∈ Finset.univ.erase s,
        (if s' = s then -∑ st ∈ Finset.univ.erase s, r s st else r s' s) * w s') =
      ∑ s' ∈ Finset.univ.erase s, w s' * r s' s :=
    Finset.sum_congr rfl fun s' hs' ↦ by simp [Finset.ne_of_mem_erase hs', mul_comm]
  rw [hrest, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conservative unilateral intensity matrix entry `R^{N, uni}_{k, s, s'}` at particle `k`. -/
def discreteUniMatrix {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUniN : Fin N → S → S → ℝ) (k : Fin N) (s s' : S) : ℝ :=
  if s' = s then -∑ st ∈ Finset.univ.erase s, rUniN k s st else rUniN k s' s
/-- Pairwise intensity matrix entry `R^{N, pair}_{k, l, s, s', sl}` for particles `k, l`. -/
def discretePairMatrix {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rPairN : Fin N → Fin N → S → S → S → ℝ) (k l : Fin N) (s s' sl : S) : ℝ :=
  if s' = s then -∑ st ∈ Finset.univ.erase s, rPairN k l s st sl else rPairN k l s' s sl

section DriftAPI
variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
  (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
  (GN : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional expansion of `discreteUniMatrix`. -/
theorem discreteUniMatrix_def (k : Fin N) (s s' : S) :
    discreteUniMatrix rUniN k s s' =
      if s' = s then -∑ st ∈ Finset.univ.erase s, rUniN k s st else rUniN k s' s := by rfl
/-- Diagonal entry of `discreteUniMatrix`. -/
@[simp, grind =] theorem discreteUniMatrix_diag (k : Fin N) (s : S) :
    discreteUniMatrix rUniN k s s = -∑ st ∈ Finset.univ.erase s, rUniN k s st := by
  rw [discreteUniMatrix_def]; simp
/-- Off-diagonal entry of `discreteUniMatrix` for `s' ≠ s`. -/
theorem discreteUniMatrix_of_ne (k : Fin N) {s s' : S} (h : s' ≠ s) :
    discreteUniMatrix rUniN k s s' = rUniN k s' s := by rw [discreteUniMatrix_def]; simp [h]
/-- Definitional expansion of `discretePairMatrix`. -/
theorem discretePairMatrix_def (k l : Fin N) (s s' sl : S) :
    discretePairMatrix rPairN k l s s' sl =
      if s' = s then -∑ st ∈ Finset.univ.erase s, rPairN k l s st sl else rPairN k l s' s sl := by
  rfl
/-- Diagonal entry of `discretePairMatrix` at `s' = s`. -/
@[simp, grind =] theorem discretePairMatrix_diag (k l : Fin N) (s sl : S) :
    discretePairMatrix rPairN k l s s sl = -∑ st ∈ Finset.univ.erase s, rPairN k l s st sl := by
  rw [discretePairMatrix_def]; simp
/-- Off-diagonal entry of `discretePairMatrix` for `s' ≠ s`. -/
theorem discretePairMatrix_of_ne (k l : Fin N) {s s' : S} (h : s' ≠ s) (sl : S) :
    discretePairMatrix rPairN k l s s' sl = rPairN k l s' s sl := by
  rw [discretePairMatrix_def]; simp [h]

/-- Finite-`N` drift `F^{G^N}_{k, s}(X)` of particle `k` and state `s` in matrix-vector form. -/
def discreteDrift (X : Fin N → S → ℝ) (k : Fin N) (s : S) : ℝ :=
  ∑ s' : S, discreteUniMatrix rUniN k s s' * X k s' +
    ∑ s' : S, X k s' * ∑ l : Fin N, ∑ sl : S,
      discretePairMatrix rPairN k l s s' sl * X l sl * (GN k l / (N : ℝ))
/-- Definitional expansion of `discreteDrift`. -/
theorem discreteDrift_def (X : Fin N → S → ℝ) (k : Fin N) (s : S) :
    discreteDrift rUniN rPairN GN X k s =
      ∑ s' : S, discreteUniMatrix rUniN k s s' * X k s' +
        ∑ s' : S, X k s' * ∑ l : Fin N, ∑ sl : S,
          discretePairMatrix rPairN k l s s' sl * X l sl * (GN k l / (N : ℝ)) := by rfl

/-- Exact equivalence between `discreteDrift` and the inflow-minus-outflow sum of
`discreteTransitionRate`. -/
theorem discreteDrift_eq_inflow_sub_outflow (X : Fin N → S → ℝ) (k : Fin N) (s : S) :
    discreteDrift rUniN rPairN GN X k s =
      ∑ s' : S, (discreteTransitionRate rUniN rPairN GN X k s' s -
        discreteTransitionRate rUniN rPairN GN X k s s') := by
  rw [discreteDrift_def]
  have huni := sum_ite_diag_sub_outflow (fun s' ↦ X k s') (rUniN k) s
  simp_rw [← discreteUniMatrix_def] at huni
  let rP : S → S → ℝ := fun a b ↦
    ∑ l : Fin N, ∑ sl : S, rPairN k l a b sl * (GN k l / (N : ℝ)) * X l sl
  have hpair_lhs : (∑ s' : S, X k s' * ∑ l : Fin N, ∑ sl : S,
        discretePairMatrix rPairN k l s s' sl * X l sl * (GN k l / (N : ℝ))) =
      ∑ s' : S, (if s' = s then -∑ st ∈ Finset.univ.erase s, rP s st else rP s' s) * X k s' := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [mul_comm (X k s')]; congr 1
    by_cases hs' : s' = s
    · subst hs'; simp only [↓reduceIte, discretePairMatrix_diag, rP, neg_mul, Finset.sum_mul,
        Finset.sum_neg_distrib]
      congr 1; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun sl _ ↦ Finset.sum_congr rfl fun st _ ↦ by ring
    · simp only [hs', ↓reduceIte, rP]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun sl _ ↦ ?_
      rw [discretePairMatrix_of_ne rPairN k l hs' sl]; ring
  rw [huni, hpair_lhs, sum_ite_diag_sub_outflow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp only [discreteTransitionRate_def, rP]; ring

/-- Decomposition of `discreteDrift` as a transition-rate-weighted sum of state-jump vectors. -/
theorem discreteDrift_eq_sum_basisStepState (X : Fin N → S → ℝ) :
    discreteDrift rUniN rPairN GN X =
      ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN X k s s' •
          (basisStepState k s' - basisStepState k s) := by
  ext k₀ s₀
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, basisStepState_apply]
  rw [Finset.sum_eq_single k₀]
  · simp only [true_and, mul_sub, Finset.sum_sub_distrib]
    have hin : (∑ s : S, ∑ s' : S,
          discreteTransitionRate rUniN rPairN GN X k₀ s s' * (if s₀ = s' then 1 else 0)) =
        ∑ s' : S, discreteTransitionRate rUniN rPairN GN X k₀ s' s₀ := by
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_eq_single s₀] <;> [simp; (intro st _ hst; simp [Ne.symm hst]);
        (intro h; exact absurd (Finset.mem_univ s₀) h)]
    have hout : (∑ s : S, ∑ s' : S,
          discreteTransitionRate rUniN rPairN GN X k₀ s s' * (if s₀ = s then 1 else 0)) =
        ∑ s' : S, discreteTransitionRate rUniN rPairN GN X k₀ s₀ s' := by
      rw [Finset.sum_eq_single s₀] <;> [simp; (intro s _ hs; simp [Ne.symm hs]);
        (intro h; exact absurd (Finset.mem_univ s₀) h)]
    rw [hin, hout, ← Finset.sum_sub_distrib, discreteDrift_eq_inflow_sub_outflow]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hk; exact absurd (Finset.mem_univ k₀) hk

/-- Vector step-function `L²` identity for `stateStepL2 (discreteDrift ...)`. -/
theorem stateStepL2_discreteDrift_eq_sum (X : Fin N → S → ℝ) :
    stateStepL2 (discreteDrift rUniN rPairN GN X) =
      ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN X k s s' •
          stateStepL2 (basisStepState k s' - basisStepState k s) := by
  rw [discreteDrift_eq_sum_basisStepState]; simp_rw [stateStepL2_sum, stateStepL2_smul]

/-- State-mass conservation of `discreteDrift` across `s : S` at each particle `k`. -/
theorem sum_discreteDrift_eq_zero (X : Fin N → S → ℝ) (k : Fin N) :
    ∑ s : S, discreteDrift rUniN rPairN GN X k s = 0 := by
  simp_rw [discreteDrift_eq_inflow_sub_outflow, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun s s' ↦ discreteTransitionRate rUniN rPairN GN X k s' s), sub_self]

/-- Step-function `GraphonStateL2 S` lift of the finite-`N` drift `discreteDrift`. -/
def discreteDriftL2 (X : Fin N → S → ℝ) : GraphonStateL2 S :=
  stateStepL2 (discreteDrift rUniN rPairN GN X)
/-- Definitional expansion of `discreteDriftL2`. -/
theorem discreteDriftL2_def (X : Fin N → S → ℝ) :
    discreteDriftL2 rUniN rPairN GN X = stateStepL2 (discreteDrift rUniN rPairN GN X) := by rfl
/-- Coordinatewise `UnitIocL2` evaluation of `discreteDriftL2`. -/
@[simp, grind =] theorem discreteDriftL2_apply (X : Fin N → S → ℝ) (s : S) :
    discreteDriftL2 rUniN rPairN GN X s =
      vecStepL2 (fun k ↦ discreteDrift rUniN rPairN GN X k s) := by rfl
/-- Expansion of `discreteDriftL2` as the sum of transition rates times basis jump vectors. -/
theorem discreteDriftL2_eq_sum (X : Fin N → S → ℝ) :
    discreteDriftL2 rUniN rPairN GN X =
      ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN X k s s' •
          stateStepL2 (basisStepState k s' - basisStepState k s) := by
  rw [discreteDriftL2_def]; exact stateStepL2_discreteDrift_eq_sum rUniN rPairN GN X
/-- Almost everywhere agreement of `discreteDriftL2` with the step function of `discreteDrift`. -/
theorem coeFn_discreteDriftL2 (X : Fin N → S → ℝ) (s : S) :
    (discreteDriftL2 rUniN rPairN GN X s : ℝ → ℝ) =ᵐ[unitIocMeasure]
      vecStepFun (fun k ↦ discreteDrift rUniN rPairN GN X k s) := by
  rw [discreteDriftL2_apply]; exact coeFn_vecStepL2 _

/-- Integral representation of `discreteDrift` on `u ∈ iocCell N k` via `matrixStepKernel GN`. -/
theorem discreteDrift_eq_integral_of_mem_iocCell (X : Fin N → S → ℝ) {k : Fin N} {u : ℝ}
    (hu : u ∈ iocCell N k) (s : S) :
    discreteDrift rUniN rPairN GN X k s =
      ∑ s' : S, vecStepFun (fun k' ↦ discreteUniMatrix rUniN k' s s') u *
          vecStepFun (fun k' ↦ X k' s') u +
        ∑ s' : S, vecStepFun (fun k' ↦ X k' s') u *
          ∑ sl : S, ∫ v,
            matrixStepKernel (Matrix.of fun k' l' ↦ discretePairMatrix rPairN k' l' s s' sl) u v *
              vecStepFun (fun l' ↦ X l' sl) v * matrixStepKernel GN u v ∂unitIocMeasure := by
  rw [discreteDrift_def]; congr 1
  · refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [vecStepFun_apply_of_mem _ hu, vecStepFun_apply_of_mem _ hu]
  · refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [vecStepFun_apply_of_mem _ hu, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun sl _ ↦ ?_
    let Mpair : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun k' l' ↦ discretePairMatrix rPairN k' l' s s' sl
    have hfun : (fun v ↦
          matrixStepKernel Mpair u v * vecStepFun (fun l' ↦ X l' sl) v * matrixStepKernel GN u v) =
        vecStepFun (fun l ↦ discretePairMatrix rPairN k l s s' sl * X l sl * GN k l) := by
      ext v
      by_cases hv : ∃ l : Fin N, v ∈ iocCell N l
      · rcases hv with ⟨l, hl⟩
        rw [matrixStepKernel_apply_of_mem Mpair hu hl, vecStepFun_apply_of_mem _ hl,
          matrixStepKernel_apply_of_mem GN hu hl, vecStepFun_apply_of_mem _ hl]
        simp [Mpair]
      · push Not at hv
        have hX0 : vecStepFun (fun l' ↦ X l' sl) v = 0 := by
          rw [vecStepFun_def]; exact Finset.sum_eq_zero fun l _ ↦ by simp [hv l]
        have hrhs0 :
            vecStepFun (fun l ↦ discretePairMatrix rPairN k l s s' sl * X l sl * GN k l) v = 0 := by
          rw [vecStepFun_def]; exact Finset.sum_eq_zero fun l _ ↦ by simp [hv l]
        rw [hX0, mul_zero, zero_mul, hrhs0]
    rw [hfun, integral_unitIocMeasure_vecStepFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
end DriftAPI

/-! ### 2. Binary State Representation -/

/-- Discrete configuration space `Fin N → S` of an `N`-particle system with state space `S`. -/
abbrev ParticleConfig (N : ℕ) (S : Type*) : Type _ := Fin N → S

section ConfigAPI
variable {N : ℕ} {S : Type*} [DecidableEq S]

/-- Binary occupation array `X_{k, s} = 1_{σ_k = s}` associated with a configuration `σ`. -/
def configIndicator (σ : Fin N → S) : Fin N → S → ℝ := fun k s ↦ if σ k = s then 1 else 0
/-- Definitional expansion of `configIndicator`. -/
theorem configIndicator_def (σ : Fin N → S) :
    configIndicator σ = fun k s ↦ if σ k = s then 1 else 0 := by rfl
/-- Pointwise evaluation of `configIndicator`. -/
@[simp, grind =] theorem configIndicator_apply (σ : Fin N → S) (k : Fin N) (s : S) :
    configIndicator σ k s = if σ k = s then 1 else 0 := by rfl
/-- Step-function `GraphonStateL2 S` embedding of a particle configuration `σ : Fin N → S`. -/
def configStepL2 (σ : Fin N → S) : GraphonStateL2 S := stateStepL2 (configIndicator σ)
/-- Definitional expansion of `configStepL2`. -/
theorem configStepL2_def (σ : Fin N → S) : configStepL2 σ = stateStepL2 (configIndicator σ) := by
  rfl
/-- Coordinatewise `UnitIocL2` evaluation of `configStepL2`. -/
@[simp, grind =] theorem configStepL2_apply (σ : Fin N → S) (s : S) :
    configStepL2 σ s = vecStepL2 (fun k ↦ configIndicator σ k s) := by rfl
/-- Nonnegativity of binary configuration indicators. -/
theorem configIndicator_nonneg (σ : Fin N → S) (k : Fin N) (s : S) :
    0 ≤ configIndicator σ k s := by rw [configIndicator_apply]; split_ifs <;> norm_num
/-- Upper bound `configIndicator σ k s ≤ 1` on binary configuration indicators. -/
theorem configIndicator_le_one (σ : Fin N → S) (k : Fin N) (s : S) :
    configIndicator σ k s ≤ 1 := by rw [configIndicator_apply]; split_ifs <;> norm_num
/-- Idempotence `(configIndicator σ k s) ^ 2 = configIndicator σ k s` of `{0, 1}` indicators. -/
theorem configIndicator_sq (σ : Fin N → S) (k : Fin N) (s : S) :
    (configIndicator σ k s) ^ 2 = configIndicator σ k s := by
  rw [configIndicator_apply]; split_ifs <;> norm_num
/-- At every particle `k`, the state indicators `configIndicator σ k s` sum to `1`. -/
theorem sum_configIndicator_eq_one [Fintype S] (σ : Fin N → S) (k : Fin N) :
    ∑ s : S, configIndicator σ k s = 1 := by simp [configIndicator_apply]

/-- Updating particle `k` to state `s'` shifts `configIndicator σ` by
`basisStepState k s' - basisStepState k (σ k)`. -/
theorem configIndicator_update (σ : Fin N → S) (k : Fin N) (s' : S) :
    configIndicator (Function.update σ k s') =
      configIndicator σ + basisStepState k s' - basisStepState k (σ k) := by
  ext k' s
  simp only [configIndicator_apply, Pi.sub_apply, Pi.add_apply, basisStepState_apply]
  by_cases hk : k' = k
  · subst hk; simp only [Function.update_self, true_and, @eq_comm S s]
    by_cases hs1 : s' = s <;> by_cases hs2 : σ k' = s <;> simp [hs1, hs2]
  · simp [hk]

/-- Updating particle `k` to state `s'` shifts `configStepL2 σ` in `GraphonStateL2 S` by
`stateStepL2 (basisStepState k s' - basisStepState k (σ k))`. -/
theorem configStepL2_update (σ : Fin N → S) (k : Fin N) (s' : S) :
    configStepL2 (Function.update σ k s') =
      configStepL2 σ + stateStepL2 (basisStepState k s' - basisStepState k (σ k)) := by
  rw [configStepL2_def, configStepL2_def, configIndicator_update, add_sub_assoc, stateStepL2_add]
end ConfigAPI

/-- Exact unit squared `L²` norm `‖configStepL2 σ‖ ^ 2 = 1` for `0 < N` and `σ : Fin N → S`. -/
@[grind =] theorem norm_sq_configStepL2 {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    [DecidableEq S] (σ : Fin N → S) : ‖configStepL2 σ‖ ^ 2 = 1 := by
  rw [configStepL2_def, norm_sq_stateStepL2, Finset.sum_comm]
  have hrow : ∀ k : Fin N, ∑ s : S, (configIndicator σ k s) ^ 2 = 1 := fun k ↦ by
    simp_rw [configIndicator_sq]; exact sum_configIndicator_eq_one σ k
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Exact unit `L²` norm `‖configStepL2 σ‖ = 1` for `0 < N` and `σ : Fin N → S`. -/
@[simp, grind =] theorem norm_configStepL2 {N : ℕ} (hN : 0 < N) {S : Type*} [Fintype S]
    [DecidableEq S] (σ : Fin N → S) : ‖configStepL2 σ‖ = 1 := by
  have hsq := norm_sq_configStepL2 hN σ; nlinarith [norm_nonneg (configStepL2 σ)]

/-! ### 3. Finite-`N` CTMC Jump Rate, Semigroup Expectation, and Generator Taylor Expansion -/

/-- Injectivity of nontrivial single-particle configuration updates: if `s₁ ≠ σ k₁`, `s₂ ≠ σ k₂`,
and `Function.update σ k₁ s₁ = Function.update σ k₂ s₂`, then `k₁ = k₂` and `s₁ = s₂`. -/
theorem eq_and_eq_of_update_eq_update {N : ℕ} {S : Type*} {σ : ParticleConfig N S}
    {k₁ k₂ : Fin N} {s₁ s₂ : S} (hs₁ : s₁ ≠ σ k₁) (_hs₂ : s₂ ≠ σ k₂)
    (h : Function.update σ k₁ s₁ = Function.update σ k₂ s₂) : k₁ = k₂ ∧ s₁ = s₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne; have hval := congrFun h k₁
    rw [Function.update_self, Function.update_of_ne hne] at hval; exact hs₁ hval
  subst hk; have hval := congrFun h k₁
  rw [Function.update_self, Function.update_self] at hval; exact ⟨rfl, hval⟩

section JumpAndSemigroupAPI
variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
  (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
  (GN : Matrix (Fin N) (Fin N) ℝ)

/-- Continuous-time Markov jump rate kernel on `Fin N → S` generated by single-particle jumps. -/
def particleJumpRate (σ σ' : Fin N → S) : ℝ :=
  ∑ k : Fin N, ∑ s' ∈ Finset.univ.erase (σ k),
    if σ' = Function.update σ k s' then
      discreteJumpIntensity rUniN rPairN GN (configIndicator σ) k (σ k) s'
    else 0
/-- Definitional expansion of `particleJumpRate`. -/
theorem particleJumpRate_def (σ σ' : Fin N → S) :
    particleJumpRate rUniN rPairN GN σ σ' =
      ∑ k : Fin N, ∑ s' ∈ Finset.univ.erase (σ k),
        if σ' = Function.update σ k s' then
          discreteJumpIntensity rUniN rPairN GN (configIndicator σ) k (σ k) s'
        else 0 := by rfl
/-- Diagonal entries of `particleJumpRate` vanish identically. -/
@[simp, grind =] theorem particleJumpRate_self (σ : Fin N → S) :
    particleJumpRate rUniN rPairN GN σ σ = 0 := by
  rw [particleJumpRate_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_
  have hne : σ ≠ Function.update σ k s' := fun h ↦
    (Finset.ne_of_mem_erase hs') (by simpa using (congrFun h k).symm)
  simp [hne]

/-- Exact jump rate of `particleJumpRate` from `σ` to `Function.update σ k s'` when `s' ≠ σ k`. -/
theorem particleJumpRate_update_of_ne (σ : Fin N → S) (k : Fin N) {s' : S} (hs' : s' ≠ σ k) :
    particleJumpRate rUniN rPairN GN σ (Function.update σ k s') =
      discreteJumpIntensity rUniN rPairN GN (configIndicator σ) k (σ k) s' := by
  rw [particleJumpRate_def, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single s']
    · simp
    · intro s'' hs'' hne
      have hupd : Function.update σ k s' ≠ Function.update σ k s'' := fun h ↦
        hne (eq_and_eq_of_update_eq_update hs' (Finset.ne_of_mem_erase hs'') h).2.symm
      simp [hupd]
    · intro hnotMem; exact absurd (Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩) hnotMem
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun s'' hs'' ↦ ?_
    have hupd : Function.update σ k s' ≠ Function.update σ k' s'' := fun h ↦
      hk' (eq_and_eq_of_update_eq_update hs' (Finset.ne_of_mem_erase hs'') h).1.symm
    simp [hupd]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact action of `ProbabilityTheory.jumpGenerator` of `particleJumpRate` on `g`. -/
theorem jumpGenerator_particleJumpRate (g : (Fin N → S) → ℝ) (σ : Fin N → S) :
    ProbabilityTheory.jumpGenerator (particleJumpRate rUniN rPairN GN) g σ =
      ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN (configIndicator σ) k s s' *
          (g (Function.update σ k s') - g σ) := by
  rw [ProbabilityTheory.jumpGenerator_apply]; simp_rw [particleJumpRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hlhs : (∑ s' ∈ Finset.univ.erase (σ k), ∑ σ' : Fin N → S,
        (if σ' = Function.update σ k s' then
          discreteJumpIntensity rUniN rPairN GN (configIndicator σ) k (σ k) s' else 0) *
          (g σ' - g σ)) =
      ∑ s' ∈ Finset.univ.erase (σ k),
        discreteJumpIntensity rUniN rPairN GN (configIndicator σ) k (σ k) s' *
          (g (Function.update σ k s') - g σ) := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_eq_single (Function.update σ k s')] <;>
      [simp; (intro σ' _ hσ'; simp [hσ']); (intro h; exact absurd (Finset.mem_univ _) h)]
  rw [hlhs]; symm; rw [Finset.sum_eq_single (σ k)]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ k))]
    simp only [Function.update_eq_self, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [discreteTransitionRate_eq_mul_discreteJumpIntensity, configIndicator_apply]; simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    have h0 : configIndicator σ k s = 0 := by simp [Ne.symm hs]
    rw [discreteTransitionRate_of_eq_zero rUniN rPairN GN h0 s', zero_mul]
  · intro h; exact absurd (Finset.mem_univ (σ k)) h

/-- Applying `jumpGenerator` of `particleJumpRate` to `σ' ↦ configIndicator σ' k₀ s₀` yields
`discreteDrift`. -/
theorem jumpGenerator_configIndicator_eq_discreteDrift (k₀ : Fin N) (s₀ : S) (σ : Fin N → S) :
    ProbabilityTheory.jumpGenerator (particleJumpRate rUniN rPairN GN)
      (fun σ' ↦ configIndicator σ' k₀ s₀) σ =
      discreteDrift rUniN rPairN GN (configIndicator σ) k₀ s₀ := by
  rw [jumpGenerator_particleJumpRate, discreteDrift_eq_sum_basisStepState]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hs : s = σ k
  · subst hs
    have hupd := congrFun (congrFun (configIndicator_update σ k s') k₀) s₀
    simp only [Pi.sub_apply, Pi.add_apply] at hupd
    rw [show configIndicator (Function.update σ k s') k₀ s₀ - configIndicator σ k₀ s₀ =
      basisStepState k s' k₀ s₀ - basisStepState k (σ k) k₀ s₀ by linarith]
  · have h0 : configIndicator σ k s = 0 := by simp [Ne.symm hs]
    rw [discreteTransitionRate_of_eq_zero rUniN rPairN GN h0 s', zero_mul, zero_mul]

/-- Transition probability `P^q_τ(1_{· = σ})(σ₀)` of the `N`-particle jump semigroup. -/
def particleTransitionProb (τ : ℝ) (σ₀ σ : Fin N → S) : ℝ :=
  ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ
    (fun η ↦ if η = σ then 1 else 0) σ₀
/-- Definitional expansion of `particleTransitionProb`. -/
theorem particleTransitionProb_def (τ : ℝ) (σ₀ σ : Fin N → S) :
    particleTransitionProb rUniN rPairN GN τ σ₀ σ =
      ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ
        (fun η ↦ if η = σ then 1 else 0) σ₀ := by rfl
/-- At time `τ = 0`, `particleTransitionProb` reduces to the Kronecker delta `1_{σ₀ = σ}`. -/
@[simp, grind =] theorem particleTransitionProb_zero (σ₀ σ : Fin N → S) :
    particleTransitionProb rUniN rPairN GN 0 σ₀ σ = if σ₀ = σ then 1 else 0 := by
  rw [particleTransitionProb_def, ProbabilityTheory.jumpSemigroup_zero_apply]

/-- Representation of `jumpSemigroup` on any scalar observable `g` via `particleTransitionProb`. -/
theorem jumpSemigroup_eq_sum_particleTransitionProb (τ : ℝ) (g : (Fin N → S) → ℝ)
    (σ₀ : Fin N → S) :
    ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ g σ₀ =
      ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ * g σ := by
  have hg : g = ∑ σ : Fin N → S, g σ • (fun η : Fin N → S ↦ if η = σ then (1 : ℝ) else 0) := by
    ext η; simp [Finset.sum_apply]
  conv_lhs => rw [hg]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, particleTransitionProb_def]

/-- Total mass conservation `∑ σ, particleTransitionProb ... τ σ₀ σ = 1` at every time `τ`. -/
@[simp, grind =] theorem sum_particleTransitionProb (τ : ℝ) (σ₀ : Fin N → S) :
    ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ = 1 := by
  have h1 := jumpSemigroup_eq_sum_particleTransitionProb rUniN rPairN GN τ (fun _ ↦ 1) σ₀
  simp only [ProbabilityTheory.jumpSemigroup_const, mul_one] at h1; exact h1.symm

/-- Time derivative of `particleTransitionProb` via the backward Kolmogorov equation. -/
theorem hasDerivAt_particleTransitionProb (σ₀ σ : Fin N → S) (τ₀ : ℝ) :
    HasDerivAt (fun τ ↦ particleTransitionProb rUniN rPairN GN τ σ₀ σ)
      (ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ₀
        (ProbabilityTheory.jumpGenerator (particleJumpRate rUniN rPairN GN)
          (fun η ↦ if η = σ then 1 else 0)) σ₀) τ₀ := by
  simp_rw [particleTransitionProb_def]
  exact ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (particleJumpRate rUniN rPairN GN)
    (fun η ↦ if η = σ then 1 else 0) σ₀ τ₀
end JumpAndSemigroupAPI

section NonnegSemigroupAPI
variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
  {rUniN : Fin N → S → S → ℝ} {rPairN : Fin N → Fin N → S → S → S → ℝ}
  {GN : Matrix (Fin N) (Fin N) ℝ}

/-- Nonnegative off-diagonal unilateral and pairwise rates together with a nonnegative matrix `GN`
imply `ProbabilityTheory.HasNonnegOffDiag` for `particleJumpRate`. -/
theorem hasNonnegOffDiag_particleJumpRate
    (hrUni : ∀ k s s', s ≠ s' → 0 ≤ rUniN k s s')
    (hrPair : ∀ k l s s' sl, s ≠ s' → 0 ≤ rPairN k l s s' sl)
    (hGN : ∀ k l, 0 ≤ GN k l) :
    ProbabilityTheory.HasNonnegOffDiag (particleJumpRate rUniN rPairN GN) := by
  rw [ProbabilityTheory.hasNonnegOffDiag_iff]; intro σ σ' _; rw [particleJumpRate_def]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun s' hs' ↦ ?_
  have hne : σ k ≠ s' := (Finset.ne_of_mem_erase hs').symm
  split_ifs
  · rw [discreteJumpIntensity_def]
    refine add_nonneg (hrUni k (σ k) s' hne)
      (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun sl _ ↦ ?_)
    exact mul_nonneg
      (mul_nonneg (hrPair k l (σ k) s' sl hne) (div_nonneg (hGN k l) (Nat.cast_nonneg N)))
      (configIndicator_nonneg σ l sl)
  · exact le_rfl

/-- Nonnegativity of `particleTransitionProb` for `0 ≤ τ` under `HasNonnegOffDiag`. -/
theorem particleTransitionProb_nonneg
    (hq : ProbabilityTheory.HasNonnegOffDiag (particleJumpRate rUniN rPairN GN))
    {τ : ℝ} (hτ : 0 ≤ τ) (σ₀ σ : Fin N → S) :
    0 ≤ particleTransitionProb rUniN rPairN GN τ σ₀ σ := by
  rw [particleTransitionProb_def]
  exact ProbabilityTheory.jumpSemigroup_nonneg hq hτ (fun _ ↦ by split_ifs <;> norm_num) σ₀

/-- Exact `L¹` normalization `∑ σ, |particleTransitionProb ... τ σ₀ σ| = 1` for `0 ≤ τ` under
`HasNonnegOffDiag`. -/
theorem sum_abs_particleTransitionProb
    (hq : ProbabilityTheory.HasNonnegOffDiag (particleJumpRate rUniN rPairN GN))
    {τ : ℝ} (hτ : 0 ≤ τ) (σ₀ : Fin N → S) :
    ∑ σ : Fin N → S, |particleTransitionProb rUniN rPairN GN τ σ₀ σ| = 1 := by
  have heq : ∀ σ : Fin N → S,
      |particleTransitionProb rUniN rPairN GN τ σ₀ σ| =
        particleTransitionProb rUniN rPairN GN τ σ₀ σ :=
    fun σ ↦ abs_of_nonneg (particleTransitionProb_nonneg hq hτ σ₀ σ)
  simp_rw [heq, sum_particleTransitionProb]
end NonnegSemigroupAPI

private lemma sum_jumpGenerator_indicator_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (Ψ : (Fin N → S) → E) (η : Fin N → S) :
    (∑ σ : Fin N → S,
        ProbabilityTheory.jumpGenerator (particleJumpRate rUniN rPairN GN)
          (fun ζ ↦ if ζ = σ then (1 : ℝ) else 0) η • Ψ σ) =
      ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN (configIndicator η) k s s' •
          (Ψ (Function.update η k s') - Ψ η) := by
  simp_rw [jumpGenerator_particleJumpRate, Finset.sum_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp_rw [mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]; congr 1
  have h1 : (∑ x : Fin N → S, (if Function.update η k s' = x then (1 : ℝ) else 0) • Ψ x) =
      Ψ (Function.update η k s') := by
    rw [Finset.sum_eq_single (Function.update η k s')] <;>
      [simp; (intro x _ hx; simp [Ne.symm hx]); (intro h; exact absurd (Finset.mem_univ _) h)]
  have h2 : (∑ x : Fin N → S, (if η = x then (1 : ℝ) else 0) • Ψ x) = Ψ η := by
    rw [Finset.sum_eq_single η] <;>
      [simp; (intro x _ hx; simp [Ne.symm hx]); (intro h; exact absurd (Finset.mem_univ _) h)]
  rw [h1, h2]

section BanachExpectationAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
  (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
  (GN : Matrix (Fin N) (Fin N) ℝ)

/-- Banach-space-valued semigroup expectation of `Ψ : (Fin N → S) → E` at time `τ`. -/
def particleExpectation (τ : ℝ) (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E) : E :=
  ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ • Ψ σ
/-- Definitional expansion of `particleExpectation`. -/
theorem particleExpectation_def (τ : ℝ) (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E) :
    particleExpectation rUniN rPairN GN τ σ₀ Ψ =
      ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ • Ψ σ := by rfl
/-- At time `τ = 0`, `particleExpectation` evaluates `Ψ` at `σ₀`. -/
@[simp, grind =] theorem particleExpectation_zero (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E) :
    particleExpectation rUniN rPairN GN 0 σ₀ Ψ = Ψ σ₀ := by
  rw [particleExpectation_def, Finset.sum_eq_single σ₀] <;>
    [simp; (intro σ _ hσ; simp [Ne.symm hσ]); (intro h; exact absurd (Finset.mem_univ σ₀) h)]
/-- Expectation of a constant vector `v : E` under `particleExpectation` equals `v`. -/
@[simp] theorem particleExpectation_const (τ : ℝ) (σ₀ : Fin N → S) (v : E) :
    particleExpectation rUniN rPairN GN τ σ₀ (fun _ ↦ v) = v := by
  rw [particleExpectation_def, ← Finset.sum_smul, sum_particleTransitionProb, one_smul]
/-- Additivity of `particleExpectation` in the Banach-valued observable. -/
theorem particleExpectation_add (τ : ℝ) (σ₀ : Fin N → S) (Ψ₁ Ψ₂ : (Fin N → S) → E) :
    particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦ Ψ₁ σ + Ψ₂ σ) =
      particleExpectation rUniN rPairN GN τ σ₀ Ψ₁ +
        particleExpectation rUniN rPairN GN τ σ₀ Ψ₂ := by
  simp only [particleExpectation_def, smul_add, Finset.sum_add_distrib]
/-- Subtractivity of `particleExpectation` in the Banach-valued observable. -/
theorem particleExpectation_sub (τ : ℝ) (σ₀ : Fin N → S) (Ψ₁ Ψ₂ : (Fin N → S) → E) :
    particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦ Ψ₁ σ - Ψ₂ σ) =
      particleExpectation rUniN rPairN GN τ σ₀ Ψ₁ -
        particleExpectation rUniN rPairN GN τ σ₀ Ψ₂ := by
  simp only [particleExpectation_def, smul_sub, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `particleExpectation`. -/
theorem particleExpectation_smul (τ : ℝ) (σ₀ : Fin N → S) (c : ℝ) (Ψ : (Fin N → S) → E) :
    particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦ c • Ψ σ) =
      c • particleExpectation rUniN rPairN GN τ σ₀ Ψ := by
  simp only [particleExpectation_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ c _

/-- Within-set Kolmogorov product-rule derivative of `particleExpectation` for a time-dependent
Banach-valued observable `Φ : ℝ → (Fin N → S) → E`. -/
theorem hasDerivWithinAt_particleExpectation_timeDep (σ₀ : Fin N → S)
    {Φ : ℝ → (Fin N → S) → E} {Φ' : (Fin N → S) → E} {s_set : Set ℝ} {τ₀ : ℝ}
    (hΦ : ∀ σ : Fin N → S, HasDerivWithinAt (fun τ ↦ Φ τ σ) (Φ' σ) s_set τ₀) :
    HasDerivWithinAt (fun τ ↦ particleExpectation rUniN rPairN GN τ σ₀ (Φ τ))
      (particleExpectation rUniN rPairN GN τ₀ σ₀ Φ' +
        particleExpectation rUniN rPairN GN τ₀ σ₀ (fun σ ↦
          ∑ k : Fin N, ∑ s : S, ∑ s' : S,
            discreteTransitionRate rUniN rPairN GN (configIndicator σ) k s s' •
              (Φ τ₀ (Function.update σ k s') - Φ τ₀ σ))) s_set τ₀ := by
  simp_rw [particleExpectation_def]
  have hsum : HasDerivWithinAt
      (fun τ ↦ ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ • Φ τ σ)
      (∑ σ : Fin N → S,
        (particleTransitionProb rUniN rPairN GN τ₀ σ₀ σ • Φ' σ +
          ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ₀
            (ProbabilityTheory.jumpGenerator (particleJumpRate rUniN rPairN GN)
              (fun η ↦ if η = σ then 1 else 0)) σ₀ • Φ τ₀ σ)) s_set τ₀ := by
    convert HasDerivWithinAt.sum fun σ (_ : σ ∈ Finset.univ) ↦
      ((hasDerivAt_particleTransitionProb rUniN rPairN GN σ₀ σ τ₀).hasDerivWithinAt).smul
        (hΦ σ) using 1
    ext τ; simp [Finset.sum_apply]
  have hgen : (∑ σ : Fin N → S,
        ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ₀
          (ProbabilityTheory.jumpGenerator (particleJumpRate rUniN rPairN GN)
            (fun η ↦ if η = σ then 1 else 0)) σ₀ • Φ τ₀ σ) =
      ∑ η : Fin N → S, particleTransitionProb rUniN rPairN GN τ₀ σ₀ η •
        ∑ k : Fin N, ∑ s : S, ∑ s' : S,
          discreteTransitionRate rUniN rPairN GN (configIndicator η) k s s' •
            (Φ τ₀ (Function.update η k s') - Φ τ₀ η) := by
    simp_rw [jumpSemigroup_eq_sum_particleTransitionProb, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← Finset.smul_sum, sum_jumpGenerator_indicator_smul]
  rwa [Finset.sum_add_distrib, hgen] at hsum

/-- Kolmogorov forward derivative of `particleExpectation` for a time-independent observable `Ψ`. -/
theorem hasDerivAt_particleExpectation (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E) (τ₀ : ℝ) :
    HasDerivAt (fun τ ↦ particleExpectation rUniN rPairN GN τ σ₀ Ψ)
      (particleExpectation rUniN rPairN GN τ₀ σ₀ (fun σ ↦
        ∑ k : Fin N, ∑ s : S, ∑ s' : S,
          discreteTransitionRate rUniN rPairN GN (configIndicator σ) k s s' •
            (Ψ (Function.update σ k s') - Ψ σ))) τ₀ := by
  rw [← hasDerivWithinAt_univ]
  simpa only [particleExpectation_const, zero_add] using
    hasDerivWithinAt_particleExpectation_timeDep rUniN rPairN GN σ₀ (Φ := fun _ ↦ Ψ)
      (fun σ ↦ (hasDerivAt_const τ₀ (Ψ σ)).hasDerivWithinAt)
end BanachExpectationAPI

/-- Continuous linear maps commute with `particleExpectation`. -/
theorem map_particleExpectation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (L : E →L[ℝ] F) (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E) :
    L (particleExpectation rUniN rPairN GN τ σ₀ Ψ) =
      particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦ L (Ψ σ)) := by
  simp only [particleExpectation_def, map_sum, map_smul]

section BanachNormBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
  {rUniN : Fin N → S → S → ℝ} {rPairN : Fin N → Fin N → S → S → S → ℝ}
  {GN : Matrix (Fin N) (Fin N) ℝ}

/-- Jensen/triangle norm inequality for `particleExpectation` when `0 ≤ τ` and `HasNonnegOffDiag`
holds. -/
theorem norm_particleExpectation_le_expectation_norm
    (hq : ProbabilityTheory.HasNonnegOffDiag (particleJumpRate rUniN rPairN GN))
    {τ : ℝ} (hτ : 0 ≤ τ) (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E) :
    ‖particleExpectation rUniN rPairN GN τ σ₀ Ψ‖ ≤
      particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦ ‖Ψ σ‖) := by
  rw [particleExpectation_def, particleExpectation_def]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (particleTransitionProb_nonneg hq hτ σ₀ σ), smul_eq_mul]

/-- Uniform supremum norm bound on `particleExpectation` when `0 ≤ τ` and `HasNonnegOffDiag`
holds: if `‖Ψ σ‖ ≤ M` for all `σ`, then `‖particleExpectation ... τ σ₀ Ψ‖ ≤ M`. -/
theorem norm_particleExpectation_le
    (hq : ProbabilityTheory.HasNonnegOffDiag (particleJumpRate rUniN rPairN GN))
    {τ : ℝ} (hτ : 0 ≤ τ) (σ₀ : Fin N → S) (Ψ : (Fin N → S) → E)
    {M : ℝ} (hΨ : ∀ σ : Fin N → S, ‖Ψ σ‖ ≤ M) :
    ‖particleExpectation rUniN rPairN GN τ σ₀ Ψ‖ ≤ M := by
  refine (norm_particleExpectation_le_expectation_norm hq hτ σ₀ Ψ).trans ?_
  rw [particleExpectation_def]
  calc ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ • ‖Ψ σ‖
      ≤ ∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ * M :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (hΨ σ) (particleTransitionProb_nonneg hq hτ σ₀ σ)
    _ = (∑ σ : Fin N → S, particleTransitionProb rUniN rPairN GN τ σ₀ σ) * M :=
        (Finset.sum_mul _ _ M).symm
    _ = M := by rw [sum_particleTransitionProb, one_mul]
end BanachNormBounds

section ExpectedStateAndTaylorAPI
variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
  (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
  (GN : Matrix (Fin N) (Fin N) ℝ)

/-- Expected `L²` step state `E[X^{G^N}(τ) | X(0) = σ₀]` in `GraphonStateL2 S`. -/
def expectedParticleStateL2 (τ : ℝ) (σ₀ : Fin N → S) : GraphonStateL2 S :=
  particleExpectation rUniN rPairN GN τ σ₀ configStepL2
/-- Definitional expansion of `expectedParticleStateL2`. -/
theorem expectedParticleStateL2_def (τ : ℝ) (σ₀ : Fin N → S) :
    expectedParticleStateL2 rUniN rPairN GN τ σ₀ =
      particleExpectation rUniN rPairN GN τ σ₀ configStepL2 := by rfl
/-- At time `τ = 0`, `expectedParticleStateL2` equals `configStepL2 σ₀`. -/
@[simp, grind =] theorem expectedParticleStateL2_zero (σ₀ : Fin N → S) :
    expectedParticleStateL2 rUniN rPairN GN 0 σ₀ = configStepL2 σ₀ := by
  rw [expectedParticleStateL2_def, particleExpectation_zero]

/-- `expectedParticleStateL2` coincides with the `stateStepL2` lift of the marginal occupation
probabilities `jumpSemigroup (particleJumpRate ...) τ (fun σ ↦ configIndicator σ k s) σ₀`. -/
theorem expectedParticleStateL2_eq_stateStepL2 (τ : ℝ) (σ₀ : Fin N → S) :
    expectedParticleStateL2 rUniN rPairN GN τ σ₀ =
      stateStepL2 (fun k s ↦
        ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) τ
          (fun σ ↦ configIndicator σ k s) σ₀) := by
  rw [expectedParticleStateL2_def, particleExpectation_def]
  simp_rw [configStepL2_def, ← stateStepL2_smul, ← stateStepL2_sum]
  congr 1; ext k s
  rw [jumpSemigroup_eq_sum_particleTransitionProb]; simp [Finset.sum_apply, smul_eq_mul]

/-- Summed first-order Taylor remainder `R̃₁` of `Φ` weighted by discrete transition rates. -/
def summedTaylorRemainder (Φ : GraphonStateL2 S → GraphonStateL2 S)
    (X : Fin N → S → ℝ) : GraphonStateL2 S :=
  ∑ k : Fin N, ∑ s : S, ∑ s' : S,
    discreteTransitionRate rUniN rPairN GN X k s s' •
      taylorFirstOrderRemainder Φ (stateStepL2 X)
        (stateStepL2 (basisStepState k s' - basisStepState k s))
/-- Definitional expansion of `summedTaylorRemainder`. -/
theorem summedTaylorRemainder_def (Φ : GraphonStateL2 S → GraphonStateL2 S)
    (X : Fin N → S → ℝ) :
    summedTaylorRemainder rUniN rPairN GN Φ X =
      ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN X k s s' •
          taylorFirstOrderRemainder Φ (stateStepL2 X)
            (stateStepL2 (basisStepState k s' - basisStepState k s)) := by rfl

/-- Reduction of `summedTaylorRemainder` at `configIndicator σ` to off-diagonal jumps. -/
theorem summedTaylorRemainder_configIndicator (Φ : GraphonStateL2 S → GraphonStateL2 S)
    (σ : Fin N → S) :
    summedTaylorRemainder rUniN rPairN GN Φ (configIndicator σ) =
      ∑ k : Fin N, ∑ s' ∈ Finset.univ.erase (σ k),
        discreteJumpIntensity rUniN rPairN GN (configIndicator σ) k (σ k) s' •
          taylorFirstOrderRemainder Φ (configStepL2 σ)
            (stateStepL2 (basisStepState k s' - basisStepState k (σ k))) := by
  rw [summedTaylorRemainder_def, ← configStepL2_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (σ k)]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ k))]
    simp only [sub_self, stateStepL2_zero, taylorFirstOrderRemainder_zero_right, smul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [discreteTransitionRate_eq_mul_discreteJumpIntensity, configIndicator_apply]; simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    have h0 : configIndicator σ k s = 0 := by simp [Ne.symm hs]
    rw [discreteTransitionRate_of_eq_zero rUniN rPairN GN h0 s', zero_smul]
  · intro h; exact absurd (Finset.mem_univ (σ k)) h

/-- **Banach Generator Taylor Identity**: for any map `Φ : GraphonStateL2 S → GraphonStateL2 S`
that is `C¹` along every single-particle jump segment out of `configStepL2 σ`, the Markov
generator action on `σ' ↦ Φ (configStepL2 σ')` decomposes into the Fréchet derivative of `Φ` along
`discreteDriftL2` plus `summedTaylorRemainder`. -/
theorem generator_taylor_expansion_configStepL2 (Φ : GraphonStateL2 S → GraphonStateL2 S)
    (σ : Fin N → S)
    (hΦ : ∀ (k : Fin N) (s' : S), ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 Φ
        (configStepL2 σ + θ • stateStepL2 (basisStepState k s' - basisStepState k (σ k)))) :
    ∑ k : Fin N, ∑ s : S, ∑ s' : S,
      discreteTransitionRate rUniN rPairN GN (configIndicator σ) k s s' •
        (Φ (configStepL2 (Function.update σ k s')) - Φ (configStepL2 σ)) =
      fderiv ℝ Φ (configStepL2 σ) (discreteDriftL2 rUniN rPairN GN (configIndicator σ)) +
        summedTaylorRemainder rUniN rPairN GN Φ (configIndicator σ) := by
  rw [discreteDriftL2_eq_sum, summedTaylorRemainder_def, ← configStepL2_def]
  simp_rw [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hs : s = σ k
  · subst hs; congr 1
    rw [configStepL2_update, taylor_first_order_of_contDiffAt_segment (hΦ k s'),
      add_assoc, add_sub_cancel_left]
  · have h0 : configIndicator σ k s = 0 := by simp [Ne.symm hs]
    rw [discreteTransitionRate_of_eq_zero rUniN rPairN GN h0 s', zero_smul, zero_smul]
end ExpectedStateAndTaylorAPI

end Papers.arxiv_2405_08623
