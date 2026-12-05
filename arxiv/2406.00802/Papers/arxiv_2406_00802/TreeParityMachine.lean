module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miłosz Stypiński, Marcin Niemiec, "Weight
   Equalization Algorithm for Tree Parity Machines", arXiv:2406.00802,
   https://arxiv.org/abs/2406.00802. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00802.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree Parity Machine Dynamics and Entropy-Based Secret Length

This module proves the foundational properties of the tree parity machine (TPM / NBTPM) model,
mutual learning rules (Equations (1)–(4)), and entropy-based secret key length (Equation (5))
from Section 2 of Miłosz Stypiński and Marcin Niemiec, *Weight Equalization Algorithm for Tree
Parity Machines* (`arXiv:2406.00802`).

## Main results

* `alteredSignum_eq_one_or_neg_one`, `neuronOutput_eq_one_or_neg_one`,
  `tpmOutput_eq_one_or_neg_one`: binary `{-1, 1}` output guarantees (`main.tex:74-80`).
* `hebbian_localField_reinforcement`: Hebbian updates on active neurons monotonically amplify
  `O · localField`, explaining the Extrema Values Effect (`main.tex:101-104, 129`).
* `mutualLearningStep_sync_same_signum`, `mutualLearningRun_sync_same_signum`,
  `mutualLearningStep_sync_of_localField_ne_zero`: synchronization invariance under mutual
  learning (`main.tex:94-118`), together with `opposite_signum_zero_localField_breaks_sync`
  exhibiting desynchronization on two zero local fields under opposite signum tie-breaking.
* `secretLength_eq_neg_sum_logb`, `secretLength_le_uniform`,
  `secretLength_eq_uniform_of_balanced_counts`, `secretLength_const_eq_zero`: exact Shannon
  entropy representation (`eq_key_length`, `main.tex:120-124`), uniform upper bound
  `K · N · log₂(2L + 1)`, uniform achievement, and constant-vector degeneracy.
-/

public section

namespace Papers.arxiv_2406_00802

open Cslib.Probability

/-! ### Binary Activation and Parity Output Properties -/

/-- `alteredSignum` always produces either `1` or `-1` (`main.tex:74`). -/
theorem alteredSignum_eq_one_or_neg_one (zeroPos : Bool) (z : ℤ) :
    alteredSignum zeroPos z = 1 ∨ alteredSignum zeroPos z = -1 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact Or.inr (alteredSignum_neg zeroPos hz)
  · cases zeroPos
    · exact Or.inr alteredSignum_zero_false
    · exact Or.inl alteredSignum_zero_true
  · exact Or.inl (alteredSignum_pos zeroPos hz)

/-- `alteredSignum` never returns `0` (`main.tex:74`). -/
theorem alteredSignum_ne_zero (zeroPos : Bool) (z : ℤ) : alteredSignum zeroPos z ≠ 0 := by
  rcases alteredSignum_eq_one_or_neg_one zeroPos z with h | h <;> simp [h]

/-- The square of `alteredSignum` is always `1`. -/
@[simp]
theorem alteredSignum_sq (zeroPos : Bool) (z : ℤ) : (alteredSignum zeroPos z) ^ 2 = 1 := by
  rcases alteredSignum_eq_one_or_neg_one zeroPos z with h | h <;> simp [h]

/-- The absolute value of `alteredSignum` is always `1`. -/
@[simp]
theorem abs_alteredSignum (zeroPos : Bool) (z : ℤ) : |alteredSignum zeroPos z| = 1 := by
  rcases alteredSignum_eq_one_or_neg_one zeroPos z with h | h <;> simp [h]

/-- On nonzero integers, `alteredSignum` is independent of the tie-breaking flag `zeroPos`. -/
theorem alteredSignum_eq_of_ne_zero (b₁ b₂ : Bool) {z : ℤ} (hz : z ≠ 0) :
    alteredSignum b₁ z = alteredSignum b₂ z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [alteredSignum_neg b₁ h, alteredSignum_neg b₂ h]
  · exact absurd rfl hz
  · rw [alteredSignum_pos b₁ h, alteredSignum_pos b₂ h]

/-- Negating the argument negates `alteredSignum` while flipping the tie-breaking flag. -/
theorem alteredSignum_neg_arg (zeroPos : Bool) (z : ℤ) :
    alteredSignum zeroPos (-z) = -alteredSignum (!zeroPos) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [alteredSignum_pos zeroPos (by omega), alteredSignum_neg (!zeroPos) hz]
    rfl
  · cases zeroPos <;> simp
  · rw [alteredSignum_neg zeroPos (by omega), alteredSignum_pos (!zeroPos) hz]

/-- Every hidden neuron output `y_k` lies in `{-1, 1}` (`neuron_output`, `main.tex:74-78`). -/
theorem neuronOutput_eq_one_or_neg_one {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) :
    neuronOutput zeroPos tpm x k = 1 ∨ neuronOutput zeroPos tpm x k = -1 := by
  rw [neuronOutput_eq]
  exact alteredSignum_eq_one_or_neg_one zeroPos _

/-- Hidden neuron outputs are never `0`. -/
theorem neuronOutput_ne_zero {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) :
    neuronOutput zeroPos tpm x k ≠ 0 := by
  rw [neuronOutput_eq]
  exact alteredSignum_ne_zero zeroPos _

/-- The square of every hidden neuron output is `1`. -/
@[simp]
theorem neuronOutput_sq {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) :
    (neuronOutput zeroPos tpm x k) ^ 2 = 1 := by
  rw [neuronOutput_eq]
  exact alteredSignum_sq zeroPos _

/-- The final TPM output `O = ∏_{k=1}^K y_k` is binary in `{-1, 1}` (`main.tex:80`). -/
theorem tpmOutput_eq_one_or_neg_one {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) :
    tpmOutput zeroPos tpm x = 1 ∨ tpmOutput zeroPos tpm x = -1 := by
  rw [tpmOutput_eq_prod]
  have hmem : ∀ s : Finset (Fin K),
      (∏ k ∈ s, neuronOutput zeroPos tpm x k) = 1 ∨
        (∏ k ∈ s, neuronOutput zeroPos tpm x k) = -1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact Or.inl (by simp)
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases neuronOutput_eq_one_or_neg_one zeroPos tpm x a with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]
  exact hmem Finset.univ

/-- The final TPM output is never `0`. -/
theorem tpmOutput_ne_zero {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) :
    tpmOutput zeroPos tpm x ≠ 0 := by
  rcases tpmOutput_eq_one_or_neg_one zeroPos tpm x with h | h <;> simp [h]

/-- The square of `tpmOutput` is always `1`. -/
@[simp]
theorem tpmOutput_sq {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) :
    (tpmOutput zeroPos tpm x) ^ 2 = 1 := by
  rcases tpmOutput_eq_one_or_neg_one zeroPos tpm x with h | h <;> simp [h]

/-- The absolute value of `tpmOutput` is always `1`. -/
@[simp]
theorem abs_tpmOutput {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) :
    |tpmOutput zeroPos tpm x| = 1 := by
  rcases tpmOutput_eq_one_or_neg_one zeroPos tpm x with h | h <;> simp [h]

/-- When every hidden neuron has a nonzero local field, `tpmOutput` is independent of the
tie-breaking convention at `0`. -/
theorem tpmOutput_eq_of_localField_ne_zero {K L N : ℕ} (b₁ b₂ : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ)
    (h : ∀ k : Fin K, localField tpm x k ≠ 0) :
    tpmOutput b₁ tpm x = tpmOutput b₂ tpm x := by
  rw [tpmOutput_eq_prod, tpmOutput_eq_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [neuronOutput_eq, neuronOutput_eq]
  exact alteredSignum_eq_of_ne_zero b₁ b₂ (h k)

/-! ### NBTPM Input Domain Monotonicity -/

/-- Binary inputs `-1` and `1` lie in `InputVal M = [-M, M]` for every `M ≥ 1` (`main.tex:72`). -/
theorem neg_one_and_one_mem_inputVal {M : ℕ} (hM : 0 < M) :
    (-1 : ℤ) ∈ Set.Icc (-(M : ℤ)) (M : ℤ) ∧ (1 : ℤ) ∈ Set.Icc (-(M : ℤ)) (M : ℤ) := by
  constructor <;> constructor <;> omega

/-- Increasing `M` monotonically enlarges the NBTPM input range `[-M, M]` (`main.tex:72`). -/
theorem inputVal_subset_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    Set.Icc (-(M₁ : ℤ)) (M₁ : ℤ) ⊆ Set.Icc (-(M₂ : ℤ)) (M₂ : ℤ) := by
  intro z ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-! ### Learning Rules (Equations 2–4), Symmetries, and Extrema Reinforcement -/

/-- Exact formula for the Hebbian learning rule (`eq_hebbian_lr`, `main.tex:101-104`). -/
theorem rawWeightUpdate_hebbian_eq {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N) :
    rawWeightUpdate .hebbian zeroPos tpm x k n =
      (tpm.weights k n : ℤ) +
        tpmOutput zeroPos tpm x * x k n *
          theta (neuronOutput zeroPos tpm x k) (tpmOutput zeroPos tpm x) := by
  rw [rawWeightUpdate_eq, rawLearningDelta_hebbian]

/-- Exact formula for the Anti-Hebbian learning rule (`eq_antihebbian_lr`, `main.tex:106-109`). -/
theorem rawWeightUpdate_antiHebbian_eq {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N) :
    rawWeightUpdate .antiHebbian zeroPos tpm x k n =
      (tpm.weights k n : ℤ) -
        tpmOutput zeroPos tpm x * x k n *
          theta (neuronOutput zeroPos tpm x k) (tpmOutput zeroPos tpm x) := by
  rw [rawWeightUpdate_eq, rawLearningDelta_antiHebbian, sub_eq_add_neg]

/-- Exact formula for the random-walk learning rule (`eq_random_walk_lr`, `main.tex:111-114`). -/
theorem rawWeightUpdate_randomWalk_eq {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N) :
    rawWeightUpdate .randomWalk zeroPos tpm x k n =
      (tpm.weights k n : ℤ) +
        x k n * theta (neuronOutput zeroPos tpm x k) (tpmOutput zeroPos tpm x) := by
  rw [rawWeightUpdate_eq, rawLearningDelta_randomWalk]

/-- When `O = 1`, the Hebbian update coincides with the random-walk update. -/
theorem rawLearningDelta_hebbian_eq_randomWalk_of_one (y x : ℤ) :
    rawLearningDelta .hebbian 1 y x = rawLearningDelta .randomWalk 1 y x := by
  simp

/-- When `O = -1`, the Anti-Hebbian update coincides with the random-walk update. -/
theorem rawLearningDelta_antiHebbian_eq_randomWalk_of_neg_one (y x : ℤ) :
    rawLearningDelta .antiHebbian (-1) y x = rawLearningDelta .randomWalk (-1) y x := by
  simp

/-- Anti-Hebbian updates are obtained from Hebbian updates by negating the input. -/
theorem rawLearningDelta_antiHebbian_eq_hebbian_neg (out y x : ℤ) :
    rawLearningDelta .antiHebbian out y x = rawLearningDelta .hebbian out y (-x) := by
  simp only [rawLearningDelta_antiHebbian, rawLearningDelta_hebbian]
  ring

/-- Inactive hidden neurons (`y_k ≠ O`) keep their weights unchanged under all three learning
rules (`main.tex:101-115`). -/
theorem rawWeightUpdate_eq_self_of_inactive {K L N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N)
    (h : neuronOutput zeroPos tpm x k ≠ tpmOutput zeroPos tpm x) :
    rawWeightUpdate rule zeroPos tpm x k n = (tpm.weights k n : ℤ) := by
  rw [rawWeightUpdate_eq]
  cases rule <;> simp [theta_eq_zero_of_ne h]

/-- Under an unclipped Hebbian update on an active neuron (`y_k = O`), the aligned local field
`O · h_k` increases by `∑_n x_{kn}^2 ≥ 0` (the reinforcement mechanism behind the Extrema Values
Effect, `main.tex:101-104, 129`). -/
theorem hebbian_localField_reinforcement {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K)
    (hact : neuronOutput zeroPos tpm x k = tpmOutput zeroPos tpm x) :
    tpmOutput zeroPos tpm x *
        (∑ n : Fin N, x k n * rawWeightUpdate .hebbian zeroPos tpm x k n) =
      tpmOutput zeroPos tpm x * localField tpm x k + ∑ n : Fin N, (x k n) ^ 2 := by
  have hsq : tpmOutput zeroPos tpm x * tpmOutput zeroPos tpm x = 1 := by
    have := tpmOutput_sq zeroPos tpm x
    linarith [sq (tpmOutput zeroPos tpm x)]
  rw [localField_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [rawWeightUpdate_hebbian_eq, theta_eq_one_of_eq hact, mul_one]
  calc
    tpmOutput zeroPos tpm x * (x k n * ((tpm.weights k n : ℤ) + tpmOutput zeroPos tpm x * x k n))
        = tpmOutput zeroPos tpm x * (x k n * (tpm.weights k n : ℤ)) +
            (tpmOutput zeroPos tpm x * tpmOutput zeroPos tpm x) * (x k n) ^ 2 := by ring
    _ = tpmOutput zeroPos tpm x * (x k n * (tpm.weights k n : ℤ)) + (x k n) ^ 2 := by
        rw [hsq, one_mul]

/-- The aligned local field strictly increases on an active neuron whenever the neuron's input
vector is nonzero. -/
theorem hebbian_localField_strict_reinforcement {K L N : ℕ} (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K)
    (hact : neuronOutput zeroPos tpm x k = tpmOutput zeroPos tpm x)
    (hx : ∃ n : Fin N, x k n ≠ 0) :
    tpmOutput zeroPos tpm x * localField tpm x k <
      tpmOutput zeroPos tpm x *
        (∑ n : Fin N, x k n * rawWeightUpdate .hebbian zeroPos tpm x k n) := by
  rw [hebbian_localField_reinforcement zeroPos tpm x k hact]
  obtain ⟨n₀, hn₀⟩ := hx
  have hpos : 0 < ∑ n : Fin N, (x k n) ^ 2 := by
    have hnonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)), (0 : ℤ) ≤ (x k n) ^ 2 :=
      fun n _ ↦ sq_nonneg (x k n)
    have hlt : (0 : ℤ) < (x k n₀) ^ 2 := sq_pos_of_ne_zero hn₀
    exact Finset.sum_pos' hnonneg ⟨n₀, Finset.mem_univ n₀, hlt⟩
  linarith

/-! ### Synchronization Invariance Under Mutual Learning -/

/-- If two synchronized TPMs (`tpmA = tpmB`) share the same signum convention, every single
mutual-learning step preserves synchronization (`main.tex:94-118`). -/
theorem mutualLearningStep_sync_same_signum {K L M N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → InputVal M) :
    (mutualLearningStep rule zeroPos zeroPos tpm tpm x).1 =
      (mutualLearningStep rule zeroPos zeroPos tpm tpm x).2 := by
  rw [mutualLearningStep_of_eq rule zeroPos zeroPos tpm tpm x rfl]

/-- Iterated mutual learning preserves synchronization unconditionally when both parties share the
same signum convention (`main.tex:94-118`). -/
theorem mutualLearningRun_sync_same_signum {K L M N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (xs : List (Fin K → Fin N → InputVal M)) :
    (mutualLearningRun rule zeroPos zeroPos tpm tpm xs).1 =
      (mutualLearningRun rule zeroPos zeroPos tpm tpm xs).2 := by
  induction xs generalizing tpm with
  | nil => simp
  | cons x xs ih =>
    simp only [mutualLearningRun_cons]
    have heq := mutualLearningStep_sync_same_signum rule zeroPos tpm x
    rw [heq]
    exact ih _

/-- Even under opposite tie-breaking conventions at `0`, synchronization is preserved on any input
where every hidden neuron has a nonzero local field. -/
theorem mutualLearningStep_sync_of_localField_ne_zero {K L M N : ℕ} (rule : LearningRule)
    (zeroPosA zeroPosB : Bool) (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → InputVal M)
    (h : ∀ k : Fin K, localField tpm (fun k n ↦ (x k n : ℤ)) k ≠ 0) :
    (mutualLearningStep rule zeroPosA zeroPosB tpm tpm x).1 =
      (mutualLearningStep rule zeroPosA zeroPosB tpm tpm x).2 := by
  have hout : tpmOutput zeroPosA tpm (fun k n ↦ (x k n : ℤ)) =
      tpmOutput zeroPosB tpm (fun k n ↦ (x k n : ℤ)) :=
    tpmOutput_eq_of_localField_ne_zero zeroPosA zeroPosB tpm _ h
  rw [mutualLearningStep_of_eq rule zeroPosA zeroPosB tpm tpm x hout]
  ext k n
  simp only [applyLearningRule_weights]
  congr 1
  rw [rawWeightUpdate_eq, rawWeightUpdate_eq, hout]
  have hneur : neuronOutput zeroPosA tpm (fun k n ↦ (x k n : ℤ)) k =
      neuronOutput zeroPosB tpm (fun k n ↦ (x k n : ℤ)) k := by
    rw [neuronOutput_eq, neuronOutput_eq]
    exact alteredSignum_eq_of_ne_zero zeroPosA zeroPosB (h k)
  rw [hneur]

/-- Under opposite tie-breaking conventions at `0` (`zeroPosA = true`, `zeroPosB = false`), an
even nonzero number of zero local fields produces matching overall outputs `O^A = O^B = 1` with
opposite hidden neuron outputs `y_k^A = 1 ≠ -1 = y_k^B`, breaking synchronization in one Hebbian
step. -/
theorem opposite_signum_zero_localField_breaks_sync :
    let tpm : TreeParityMachine 2 1 1 := ⟨fun _ _ ↦ zeroWeightVal 1⟩
    let x : Fin 2 → Fin 1 → InputVal 1 := fun _ _ ↦ ⟨1, by omega, by omega⟩
    let res := mutualLearningStep .hebbian true false tpm tpm x
    res.1 ≠ res.2 := by
  intro tpm x res hEq
  have hlf : ∀ k : Fin 2, localField tpm (fun k n ↦ (x k n : ℤ)) k = 0 := by
    intro k
    simp [localField_eq_sum, tpm, x]
  have hyA : ∀ k : Fin 2, neuronOutput true tpm (fun k n ↦ (x k n : ℤ)) k = 1 := by
    intro k
    rw [neuronOutput_eq, hlf k, alteredSignum_zero_true]
  have hyB : ∀ k : Fin 2, neuronOutput false tpm (fun k n ↦ (x k n : ℤ)) k = -1 := by
    intro k
    rw [neuronOutput_eq, hlf k, alteredSignum_zero_false]
  have houtA : tpmOutput true tpm (fun k n ↦ (x k n : ℤ)) = 1 := by
    rw [tpmOutput_eq_prod]
    simp [hyA]
  have houtB : tpmOutput false tpm (fun k n ↦ (x k n : ℤ)) = 1 := by
    rw [tpmOutput_eq_prod]
    simp [hyB]
  have hstep : res = (applyLearningRule .hebbian true tpm (fun k n ↦ (x k n : ℤ)),
      applyLearningRule .hebbian false tpm (fun k n ↦ (x k n : ℤ))) :=
    mutualLearningStep_of_eq .hebbian true false tpm tpm x (houtA.trans houtB.symm)
  have hw := congrArg (fun m : TreeParityMachine 2 1 1 ↦ (m.weights 0 0 : ℤ)) hEq
  simp only [hstep, applyLearningRule_weights, clipWeight_val, rawWeightUpdate_hebbian_eq,
    houtA, houtB, hyA, hyB, theta_self] at hw
  have hth : theta (-1) 1 = 0 := theta_eq_zero_of_ne (by decide)
  rw [hth] at hw
  simp [tpm, x] at hw

/-! ### Shannon Entropy and Theoretical Secret Key Length (Equation 5) -/

/-- Exact base-2 Shannon entropy formula `H(p) = - ∑_a p(a) · log₂(p(a))` connecting
`Cslib.Probability.PMF.entropy` to Equation (5) (`eq_key_length`, `main.tex:122`). -/
theorem pmf_entropy_eq_neg_sum_logb {α : Type*} [Fintype α] (p : PMF α) :
    PMF.entropy p = -∑ a : α, (p a).toReal * Real.logb 2 (p a).toReal := by
  rw [PMF.entropy_eq_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.negMulLog_eq_neg, Real.logb]
  ring

/-- Equation (5) (`eq_key_length`, `main.tex:121-124`): the theoretical secret key length equals
`K · N · (- ∑_{l=-L}^L p_l log₂ p_l)`. -/
theorem secretLength_eq_neg_sum_logb {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    secretLength tpm hK hN =
      (K * N : ℝ) *
        (-∑ l : WeightVal L,
          (empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN) l).toReal *
            Real.logb 2
              (empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN) l).toReal) := by
  rw [secretLength_eq, weightEntropy_eq, pmf_entropy_eq_neg_sum_logb]

/-- Empirical weight entropy is always nonnegative. -/
theorem weightEntropy_nonneg {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : 0 ≤ weightEntropy tpm hK hN := by
  rw [weightEntropy_eq]
  exact PMF.entropy_nonneg _

/-- Theoretical secret key length is always nonnegative. -/
theorem secretLength_nonneg {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : 0 ≤ secretLength tpm hK hN := by
  rw [secretLength_eq]
  exact mul_nonneg (by positivity) (weightEntropy_nonneg tpm hK hN)

/-- Empirical weight entropy is bounded above by `log₂(2L + 1)` (`main.tex:120`). -/
theorem weightEntropy_le_logb {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    weightEntropy tpm hK hN ≤ Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  rw [weightEntropy_eq]
  have h := PMF.entropy_le_log_card
    (empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN))
  rwa [card_weightVal] at h

/-- Theoretical secret key length is bounded above by the uniform ideal `K · N · log₂(2L + 1)`
(`main.tex:120`). -/
theorem secretLength_le_uniform {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    secretLength tpm hK hN ≤ (K * N : ℝ) * Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  rw [secretLength_eq]
  exact mul_le_mul_of_nonneg_left (weightEntropy_le_logb tpm hK hN) (by positivity)

/-- Entropy of the uniform distribution on `[-L, L]` equals `log₂(2L + 1)` (`main.tex:120`). -/
theorem entropy_uniform_weightVal (L : ℕ) :
    @PMF.entropy (WeightVal L) _ (@PMF.uniformOfFintype (WeightVal L) _ (weightVal_nonempty L)) =
      Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  have : Nonempty (WeightVal L) := weightVal_nonempty L
  have h := PMF.entropy_uniform (α := WeightVal L)
  rwa [card_weightVal] at h

/-- If every weight value in `[-L, L]` appears equally often in `tpm`, its empirical distribution
is uniform on `[-L, L]` and its secret length attains `K · N · log₂(2L + 1)` (`main.tex:120`). -/
theorem secretLength_eq_uniform_of_balanced_counts {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N)
    (hbal : ∀ l : WeightVal L, (2 * L + 1) * (flattenWeights tpm).count l = K * N) :
    secretLength tpm hK hN = (K * N : ℝ) * Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  have : Nonempty (WeightVal L) := weightVal_nonempty L
  have hpmf : empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN) =
      PMF.uniformOfFintype (WeightVal L) := by
    ext l
    rw [empiricalPMF_apply, PMF.uniformOfFintype_apply, length_flattenWeights, card_weightVal]
    have hKNpos : 0 < K * N := Nat.mul_pos hK hN
    have h2Lpos : 0 < 2 * L + 1 := Nat.succ_pos _
    have hKN_ne : ((K * N : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast hKNpos.ne'
    have hKN_top : ((K * N : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h2L_ne : ((2 * L + 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast h2Lpos.ne'
    have h2L_top : ((2 * L + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_inv_mul, ← one_mul (((2 * L + 1 : ℕ) : ENNReal)⁻¹)]
    have hmul : ((2 * L + 1 : ℕ) : ENNReal) * (((flattenWeights tpm).count l : ℕ) : ENNReal) =
        ((K * N : ℕ) : ENNReal) := by
      exact_mod_cast hbal l
    calc
      ((K * N : ℕ) : ENNReal)⁻¹ * (((flattenWeights tpm).count l : ℕ) : ENNReal)
          = (((2 * L + 1 : ℕ) : ENNReal)⁻¹ * ((2 * L + 1 : ℕ) : ENNReal)) *
              (((K * N : ℕ) : ENNReal)⁻¹ * (((flattenWeights tpm).count l : ℕ) : ENNReal)) := by
            rw [ENNReal.inv_mul_cancel h2L_ne h2L_top, one_mul]
      _ = ((2 * L + 1 : ℕ) : ENNReal)⁻¹ *
            (((K * N : ℕ) : ENNReal)⁻¹ *
              (((2 * L + 1 : ℕ) : ENNReal) * (((flattenWeights tpm).count l : ℕ) : ENNReal))) := by
            ring
      _ = 1 * ((2 * L + 1 : ℕ) : ENNReal)⁻¹ := by
            rw [hmul, ENNReal.inv_mul_cancel hKN_ne hKN_top, mul_one, one_mul]
  rw [secretLength_eq, weightEntropy_eq, hpmf]
  have h := PMF.entropy_uniform (α := WeightVal L)
  rw [card_weightVal] at h
  rw [h]

/-- A constant weight matrix has zero empirical entropy and zero theoretical secret key length. -/
theorem weightEntropy_const_eq_zero {K L N : ℕ} (c : WeightVal L) (hK : 0 < K) (hN : 0 < N) :
    weightEntropy (⟨fun _ _ ↦ c⟩ : TreeParityMachine K L N) hK hN = 0 := by
  let tpm : TreeParityMachine K L N := ⟨fun _ _ ↦ c⟩
  have hpmf : empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN) =
      PMF.pure c := by
    ext l
    rw [empiricalPMF_apply, PMF.pure_apply]
    have hall : ∀ x ∈ flattenWeights tpm, x = c := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hiKN : i < K * N := by rwa [length_flattenWeights] at hi
      have hk : i / N < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hn : i % N < N := Nat.mod_lt i hN
      have hdiv : (i / N) * N + i % N = i := by
        have := Nat.div_add_mod i N
        linarith
      have hget := getElem_flattenWeights tpm ⟨i / N, hk⟩ ⟨i % N, hn⟩
        (by simpa [hdiv] using hi)
      simpa [hdiv, tpm] using hget
    by_cases hl : l = c
    · subst hl
      have hcnt : (flattenWeights tpm).count l = (flattenWeights tpm).length := by
        rw [List.count_eq_length]
        intro x hx
        exact (hall x hx).symm
      have hlen_ne : ((flattenWeights tpm).length : ENNReal) ≠ 0 := by
        have hpos : 0 < (flattenWeights tpm).length :=
          List.length_pos_of_ne_nil (flattenWeights_ne_nil tpm hK hN)
        exact_mod_cast hpos.ne'
      rw [hcnt]
      simp only [↓reduceIte]
      exact ENNReal.div_self hlen_ne (ENNReal.natCast_ne_top _)
    · have hcnt : (flattenWeights tpm).count l = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact hl (hall l hmem)
      rw [hcnt]
      simp [hl]
  rw [weightEntropy_eq, hpmf, PMF.entropy_pure]

/-- A constant weight matrix has theoretical secret key length `0`. -/
theorem secretLength_const_eq_zero {K L N : ℕ} (c : WeightVal L) (hK : 0 < K) (hN : 0 < N) :
    secretLength (⟨fun _ _ ↦ c⟩ : TreeParityMachine K L N) hK hN = 0 := by
  rw [secretLength_eq, weightEntropy_const_eq_zero c hK hN, mul_zero]

end Papers.arxiv_2406_00802
