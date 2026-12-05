module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12649.Distance
public import Papers.arxiv_2407_12649.Gaussian
public import Papers.arxiv_2407_12649.Hierarchy
public import Papers.arxiv_2407_12649.QueryModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Learning Fermionic Gaussian Operations (Section 2 & Theorem 1)

This module formalizes the learning algorithm of Section 2 of Cudby and Strelchuk, *Learning
Gaussian Operations and the Matchgate Hierarchy* (`arXiv:2407.12649`, `main.tex:192-373`),
complementing the Section 2.2 correlation identities in `Correlations.lean`:

* **Step 1** (`step1Circuit`, `step1Protocol`): Majorana–Bell sampling for estimating `|Q_{μν}|`
  (`main.tex:217-246`), with uniform Bernoulli square-root concentration.
* **Step 2** (`step2Circuit`, `step2Protocol`): worst-case relative sign recovery via two-mode
  Givens rotations and finite-PMF Bernstein concentration (works for every `Q ∈ O(2n)`).
* **Step 3** (`nearestOrthogonal`, `step3Circuit`, `rowSignSet`): nearest-orthogonal projection,
  row-wise sign fixing (`M_R = M γ_P`, `main.tex:331-367`), and majority-amplified Bell sampling.
* **Theorem 1** (`gaussianLearner`, `thm_m2_learn`, `thm_gaussian_learn`): learning any unknown
  `M ∈ ℳ₂` (and hence `M ∈ 𝒢_n`) to error `D(M, M') ≤ 36 n η` (and `≤ 36 n³ η`) with probability
  `≥ 1 - δ` using `Õ((n / η)²)` queries (`main.tex:208-211`).

## Main definitions

* `Papers.arxiv_2407_12649.step1Circuit` and `step1Protocol`: Bell-sampling magnitude learner.
* `Papers.arxiv_2407_12649.step2Circuit` and `step2Protocol`: Givens-rotation sign learner.
* `Papers.arxiv_2407_12649.nearestOrthogonal` and `liftOrthogonal`: `O(2n)` projection & lift.
* `Papers.arxiv_2407_12649.step3Circuit`: row-sign recovery Bell-sampling circuit.
* `Papers.arxiv_2407_12649.gaussianLearner`: complete adaptive `ℳ₂` / `𝒢_n` learner.

## Main results

* `step1Circuit_bellPMF_singleton`: `Pr[{ν}] = Q_{μν}²` (`main.tex:237`).
* `step2Circuit_bellPMF_left` and `step2Circuit_bellPMF_right`: Givens Born probabilities.
* `step3Circuit_bellPMF_apply`: `Pr[P] = 1 - D(M γ_P, M̂)²` (`main.tex:355-360`).
* `thm_m2_learn` and `thm_gaussian_learn`: **Theorem 1** (`thm:m2_learn`, `main.tex:208-211`).
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped Kronecker ENNReal

/-! ### 1. Step 1: Majorana–Bell Measurement for Magnitudes `|Q_{μν}|` (`main.tex:217-246`) -/

/-- Step 1 Bell-sampling circuit for generator `γ_μ`: applies `(M γ_μ M†) ⊗ I` to `|Φ_{2^n}⟩`
using 2 queries (`main.tex:217-237`). -/
noncomputable def step1Circuit {n : ℕ} (μ : Fin (2 * n)) : OracleCircuit n :=
  [.oracle,
   .fixed (majorana μ ⊗ₖ 1)
     (kronecker_mem_unitaryGroup (majorana_mem_unitaryGroup μ) (one_mem _)),
   .oracleAdj]

theorem step1Circuit_queryCount {n : ℕ} (μ : Fin (2 * n)) :
    (step1Circuit μ).queryCount = 2 := by
  simp [step1Circuit]

theorem step1Circuit_eval {n : ℕ} (μ : Fin (2 * n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleCircuit.eval M (step1Circuit μ) = (M * majorana μ * Mᴴ) ⊗ₖ 1 := by
  simp only [step1Circuit, OracleCircuit.eval_cons, OracleCircuit.eval_nil, OracleGate.eval_oracle,
    OracleGate.eval_fixed, OracleGate.eval_oracleAdj, mul_one]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one, Matrix.mul_assoc]

/-- Born-rule probability of singleton `{ν}` in Step 1 (`main.tex:237`):
if `M γ_μ M† = ∑_τ Q_{μτ} γ_τ`, then `Pr[{ν}] = Q_{μν}²`. -/
theorem step1Circuit_bellPMF_singleton {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (μ ν : Fin (2 * n)) :
    (step1Circuit μ).bellPMF M hM {ν} = ENNReal.ofReal (Q μ ν ^ 2) := by
  rw [(step1Circuit μ).bellPMF_apply_kronecker hM (step1Circuit_eval μ M) {ν},
      Matrix.transpose_one, mul_one, hact μ, Finset.mul_sum, Matrix.trace_sum]
  have htr :
      ∑ τ : Fin (2 * n), Matrix.trace ((majoranaMonomial {ν})ᴴ * ((Q μ τ : ℂ) • majorana τ)) =
      (Q μ ν : ℂ) * (2 ^ n : ℂ) := by
    rw [Finset.sum_eq_single ν]
    · rw [Matrix.mul_smul, Matrix.trace_smul, ← majoranaMonomial_singleton ν,
          trace_majoranaMonomial_conjTranspose_mul]
      simp
    · intro τ _ hτ
      rw [Matrix.mul_smul, Matrix.trace_smul, ← majoranaMonomial_singleton τ,
          trace_majoranaMonomial_conjTranspose_mul]
      have hne : ({ν} : Finset (Fin (2 * n))) ≠ {τ} := by
        intro h; exact hτ (Finset.singleton_injective h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ ν) h
  rw [htr, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem step1Circuit_bellPMF_singleton_toReal {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (μ ν : Fin (2 * n)) :
    ((step1Circuit μ).bellPMF M hM {ν}).toReal = Q μ ν ^ 2 := by
  rw [step1Circuit_bellPMF_singleton hM hact μ ν, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Step 1 adaptive protocol: performs `K₁` Majorana–Bell measurements per generator `γ_μ`
and outputs the magnitude matrix `Q̃_{μν} = √(p̂_{μν})` (`main.tex:240-245`). -/
noncomputable def step1Protocol (n K₁ : ℕ) :
    QuantumQueryProtocol n (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :=
  QuantumQueryProtocol.seqFin fun μ : Fin (2 * n) =>
    (QuantumQueryProtocol.repeatMeasureBell (step1Circuit μ) K₁).map fun ω ν =>
      Real.sqrt ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ))

theorem step1Protocol_maxQueries_le (n K₁ : ℕ) :
    (step1Protocol n K₁).maxQueries ≤ 4 * n * K₁ := by
  refine le_trans (QuantumQueryProtocol.maxQueries_seqFin_le _) ?_
  have hterm : ∀ μ : Fin (2 * n),
      ((QuantumQueryProtocol.repeatMeasureBell (step1Circuit μ) K₁).map
        (fun ω ν => Real.sqrt
          ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ)))).maxQueries =
      2 * K₁ := fun μ => by
    rw [QuantumQueryProtocol.maxQueries_map, QuantumQueryProtocol.maxQueries_repeatMeasureBell,
        step1Circuit_queryCount, mul_comm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  linarith

/-- Concentration of Step 1: with failure probability `≤ 8 n² exp(-K₁ η² / 16)`, every entry
satisfies `|Q̃_{μν} - |Q_{μν}|| ≤ η`. -/
theorem step1Protocol_failure_le {n K₁ : ℕ} {η : ℝ} (hη : 0 < η)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν) :
    ((step1Protocol n K₁).run M hM).toOuterMeasure
      {Qtilde : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ |
        ∀ μ ν : Fin (2 * n), abs (Qtilde μ ν - |Q μ ν|) ≤ η}ᶜ ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * Real.exp (-(K₁ : ℝ) * η ^ 2 / 16)) := by
  have hrow : ∀ μ : Fin (2 * n),
      (((QuantumQueryProtocol.repeatMeasureBell (step1Circuit μ) K₁).map fun ω ν =>
          Real.sqrt
            ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ))).run M hM).toOuterMeasure
        {r : Fin (2 * n) → ℝ | ∀ ν, abs (r ν - |Q μ ν|) ≤ η}ᶜ ≤
      ENNReal.ofReal (4 * (n : ℝ) * Real.exp (-(K₁ : ℝ) * η ^ 2 / 16)) := by
    intro μ
    rw [QuantumQueryProtocol.run_map, QuantumQueryProtocol.run_repeatMeasureBell,
        PMF.toOuterMeasure_map_apply]
    set piμ := Cslib.Probability.PMF.pi (fun _ : Fin K₁ => (step1Circuit μ).bellPMF M hM)
    have hsub :
        ((fun (ω : Fin K₁ → Finset (Fin (2 * n))) (ν : Fin (2 * n)) =>
            Real.sqrt ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ))) ⁻¹'
          {r : Fin (2 * n) → ℝ | ∀ ν, abs (r ν - |Q μ ν|) ≤ η}ᶜ) ⊆
        ⋃ ν : Fin (2 * n),
          {ω : Fin K₁ → Finset (Fin (2 * n)) |
            η < abs (Real.sqrt ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ)) -
              |Q μ ν|)} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      rcases hω with ⟨ν, hν⟩
      exact Set.mem_iUnion.mpr ⟨ν, hν⟩
    refine le_trans (piμ.toOuterMeasure.mono hsub) ?_
    refine le_trans (MeasureTheory.measure_iUnion_fintype_le piμ.toOuterMeasure _) ?_
    have hsingle : ∀ ν : Fin (2 * n),
        piμ.toOuterMeasure
          {ω : Fin K₁ → Finset (Fin (2 * n)) |
            η < abs (Real.sqrt ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ)) -
              |Q μ ν|)} ≤
        ENNReal.ofReal (2 * Real.exp (-(K₁ : ℝ) * η ^ 2 / 16)) := by
      intro ν
      have hconc := bernoulli_sqrt_concentration (m := K₁) ((step1Circuit μ).bellPMF M hM)
        (fun S => S = {ν}) (γ := η / 2) (by positivity)
      have hmean :
          ∑ S : Finset (Fin (2 * n)),
            (((step1Circuit μ).bellPMF M hM S).toReal * if S = {ν} then (1 : ℝ) else 0) =
          Q μ ν ^ 2 := by
        rw [Finset.sum_eq_single ({ν} : Finset (Fin (2 * n)))
          (fun S _ hS => by simp [hS]) (by simp)]
        simp [step1Circuit_bellPMF_singleton_toReal hM hact μ ν]
      have hsqrt : Real.sqrt (Q μ ν ^ 2) = |Q μ ν| := Real.sqrt_sq_eq_abs (Q μ ν)
      have h2g : 2 * (η / 2) = η := by ring
      have hexp : -(K₁ : ℝ) * (η / 2) ^ 2 / 4 = -(K₁ : ℝ) * η ^ 2 / 16 := by ring
      simpa only [hmean, hsqrt, h2g, hexp] using hconc
    refine le_trans (Finset.sum_le_sum fun ν _ => hsingle ν) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [Real.exp_pos (-(K₁ : ℝ) * η ^ 2 / 16)]
  have hseq := QuantumQueryProtocol.toOuterMeasure_run_seqFin_compl_le hM
    (fun μ : Fin (2 * n) =>
      (QuantumQueryProtocol.repeatMeasureBell (step1Circuit μ) K₁).map fun ω ν =>
        Real.sqrt ((∑ j : Fin K₁, if ω j = {ν} then (1 : ℝ) else 0) / (K₁ : ℝ)))
    (fun μ => {r : Fin (2 * n) → ℝ | ∀ ν, abs (r ν - |Q μ ν|) ≤ η})
    (fun _ => ENNReal.ofReal (4 * (n : ℝ) * Real.exp (-(K₁ : ℝ) * η ^ 2 / 16)))
    hrow
  refine le_trans hseq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  ring_nf
  exact le_refl _

/-! ### 2. Step 2: Worst-Case Relative Sign Recovery via Givens Rotations -/

/-- Step 2 Givens-rotation Bell-sampling circuit (`queryCount = 2`):
applies `(U ⊗ U*) (M γ_μ M† ⊗ I)` where `U = givensRotation α β`. -/
noncomputable def step2Circuit {n : ℕ} (μ α β : Fin (2 * n)) (hαβ : α ≠ β) : OracleCircuit n :=
  [.fixed (givensRotation α β ⊗ₖ (givensRotation α β).map star)
     (kronecker_mem_unitaryGroup (givensRotation_mem_unitaryGroup hαβ)
       (map_star_mem_unitaryGroup (givensRotation_mem_unitaryGroup hαβ))),
   .oracle,
   .fixed (majorana μ ⊗ₖ 1)
     (kronecker_mem_unitaryGroup (majorana_mem_unitaryGroup μ) (one_mem _)),
   .oracleAdj]

theorem step2Circuit_queryCount {n : ℕ} (μ α β : Fin (2 * n)) (hαβ : α ≠ β) :
    (step2Circuit μ α β hαβ).queryCount = 2 := by
  simp [step2Circuit]

theorem step2Circuit_eval {n : ℕ} (μ α β : Fin (2 * n)) (hαβ : α ≠ β)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleCircuit.eval M (step2Circuit μ α β hαβ) =
      (givensRotation α β * (M * majorana μ * Mᴴ)) ⊗ₖ (givensRotation α β).map star := by
  simp only [step2Circuit, OracleCircuit.eval_cons, OracleCircuit.eval_nil, OracleGate.eval_oracle,
    OracleGate.eval_fixed, OracleGate.eval_oracleAdj, mul_one]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      mul_one, mul_one, mul_one, Matrix.mul_assoc]

private theorem givens_conj_sum_majorana {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β)
    (q : Fin (2 * n) → ℝ) :
    givensRotation α β * (∑ ν : Fin (2 * n), (q ν : ℂ) • majorana ν) * (givensRotation α β)ᴴ =
      ((((q α + q β) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • majorana α +
      ((((q β - q α) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • majorana β +
      ∑ ν ∈ (Finset.univ.erase α).erase β, (q ν : ℂ) • majorana ν := by
  rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ ν : Fin (2 * n),
      givensRotation α β * ((q ν : ℂ) • majorana ν) * (givensRotation α β)ᴴ =
      (q ν : ℂ) • (givensRotation α β * majorana ν * (givensRotation α β)ᴴ) := fun ν => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm]
  have hβ_mem : β ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨Ne.symm hαβ, Finset.mem_univ β⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase (Finset.univ.erase α) _ hβ_mem,
      givensRotation_conj_left hαβ, givensRotation_conj_right hαβ]
  have hrest :
      ∑ ν ∈ (Finset.univ.erase α).erase β,
        (q ν : ℂ) • (givensRotation α β * majorana ν * (givensRotation α β)ᴴ) =
      ∑ ν ∈ (Finset.univ.erase α).erase β, (q ν : ℂ) • majorana ν := by
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hνβ : ν ≠ β := Finset.ne_of_mem_erase hν
    have hνα : ν ≠ α := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hν)
    rw [givensRotation_conj_other hαβ hνα hνβ]
  rw [hrest, ← add_assoc]
  congr 1
  rw [smul_smul, smul_smul, smul_sub, smul_add]
  have h1 :
      (((q α : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • majorana α -
       ((q α : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • majorana β) +
      (((q β : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • majorana α +
       ((q β : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • majorana β) =
      (((q α : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) + ((q β : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
        majorana α +
      (((q β : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) - ((q α : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
        majorana β := by
    rw [add_smul, sub_smul]; abel
  rw [h1]
  congr 2 <;> push_cast <;> ring

private theorem step2Circuit_bellPMF_pair {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (μ α β : Fin (2 * n)) (hαβ : α ≠ β) :
    ((step2Circuit μ α β hαβ).bellPMF M hM {α}).toReal = (Q μ α + Q μ β) ^ 2 / 2 ∧
    ((step2Circuit μ α β hαβ).bellPMF M hM {β}).toReal = (Q μ β - Q μ α) ^ 2 / 2 := by
  have htr_eq : ∀ τ : Fin (2 * n),
      (step2Circuit μ α β hαβ).bellPMF M hM {τ} =
      ENNReal.ofReal
        (‖(2 ^ n : ℂ)⁻¹ *
          Matrix.trace ((majoranaMonomial {τ})ᴴ *
            (givensRotation α β * (M * majorana μ * Mᴴ) * (givensRotation α β)ᴴ))‖ ^ 2) := by
    intro τ
    rw [(step2Circuit μ α β hαβ).bellPMF_apply_kronecker hM (step2Circuit_eval μ α β hαβ M) {τ}]
    have hmapT : ((givensRotation α β).map star)ᵀ = (givensRotation α β)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hmapT, Matrix.mul_assoc]
  have hsqrt2_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 2⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have htr_single : ∀ (a b : Fin (2 * n)),
      Matrix.trace ((majoranaMonomial {a})ᴴ * majorana b) = if a = b then (2 ^ n : ℂ) else 0 := by
    intro a b
    rw [← majoranaMonomial_singleton b, trace_majoranaMonomial_conjTranspose_mul]
    by_cases h : a = b
    · subst h; simp
    · have hne : ({a} : Finset (Fin (2 * n))) ≠ {b} := fun heq => h (Finset.singleton_injective heq)
      simp [h, hne]
  constructor
  · rw [htr_eq α, hact μ, givens_conj_sum_majorana hαβ (Q μ),
        Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
        Finset.mul_sum, Matrix.trace_sum]
    have hrest0 :
        ∑ ν ∈ (Finset.univ.erase α).erase β,
          Matrix.trace ((majoranaMonomial {α})ᴴ * ((Q μ ν : ℂ) • majorana ν)) = 0 := by
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hνα : ν ≠ α := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hν)
      rw [Matrix.mul_smul, Matrix.trace_smul, htr_single α ν, ite_eq_right (Ne.symm hνα), smul_zero]
    rw [hrest0, htr_single α α, htr_single α β, ite_eq_left rfl, ite_eq_right hαβ,
        smul_zero, add_zero, add_zero, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ h2ne, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsqrt2_sq,
        ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]
  · rw [htr_eq β, hact μ, givens_conj_sum_majorana hαβ (Q μ),
        Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
        Finset.mul_sum, Matrix.trace_sum]
    have hrest0 :
        ∑ ν ∈ (Finset.univ.erase α).erase β,
          Matrix.trace ((majoranaMonomial {β})ᴴ * ((Q μ ν : ℂ) • majorana ν)) = 0 := by
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hνβ : ν ≠ β := Finset.ne_of_mem_erase hν
      rw [Matrix.mul_smul, Matrix.trace_smul, htr_single β ν, ite_eq_right (Ne.symm hνβ), smul_zero]
    rw [hrest0, htr_single β α, htr_single β β, ite_eq_right (Ne.symm hαβ), ite_eq_left rfl,
        smul_zero, zero_add, add_zero, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ h2ne, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsqrt2_sq,
        ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

/-- Born-rule probability of `{α}` in Step 2: `Pr[{α}] = (Q_{μα} + Q_{μβ})² / 2`. -/
theorem step2Circuit_bellPMF_left {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (μ α β : Fin (2 * n)) (hαβ : α ≠ β) :
    ((step2Circuit μ α β hαβ).bellPMF M hM {α}).toReal = (Q μ α + Q μ β) ^ 2 / 2 :=
  (step2Circuit_bellPMF_pair hM hact μ α β hαβ).1

/-- Born-rule probability of `{β}` in Step 2: `Pr[{β}] = (Q_{μβ} - Q_{μα})² / 2`. -/
theorem step2Circuit_bellPMF_right {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (μ α β : Fin (2 * n)) (hαβ : α ≠ β) :
    ((step2Circuit μ α β hαβ).bellPMF M hM {β}).toReal = (Q μ β - Q μ α) ^ 2 / 2 :=
  (step2Circuit_bellPMF_pair hM hact μ α β hαβ).2

/-- Pivot column `α = argmax_ν Q̃_{μν}` in row `μ` (for `n ≥ 1`). -/
noncomputable def rowPivot {n : ℕ} (hn : 1 ≤ n)
    (Qtilde : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (μ : Fin (2 * n)) : Fin (2 * n) :=
  (Finset.exists_max_image Finset.univ (fun ν => Qtilde μ ν)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose

private theorem rowPivot_ge {n : ℕ} (hn : 1 ≤ n)
    (Qtilde : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (μ ν : Fin (2 * n)) :
    Qtilde μ ν ≤ Qtilde μ (rowPivot hn Qtilde μ) :=
  (Finset.exists_max_image Finset.univ (fun τ => Qtilde μ τ)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose_spec.2 ν (Finset.mem_univ ν)

/-- Step 2 adaptive protocol: for each row `μ` and column `β`, uses the Givens circuit
`step2Circuit μ α β` (`α = rowPivot Q̃ μ`) to estimate `sgn(Q_{μα} Q_{μβ})` and output the signed
matrix `Q̄` (up to one unknown sign per row). -/
noncomputable def step2Protocol {n : ℕ} (hn : 1 ≤ n) (K₂ : ℕ)
    (Qtilde : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    QuantumQueryProtocol n (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :=
  QuantumQueryProtocol.seqFin fun μ : Fin (2 * n) =>
    let α := rowPivot hn Qtilde μ
    QuantumQueryProtocol.seqFin fun β : Fin (2 * n) =>
      if h : α = β then
        QuantumQueryProtocol.pure (Qtilde μ β)
      else
        (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ α β h) K₂).map fun ω =>
          let zBar : ℝ :=
            (∑ j : Fin K₂, if ω j = {α} then (1 : ℝ) else if ω j = {β} then -1 else 0) /
              (K₂ : ℝ)
          (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β

theorem step2Protocol_maxQueries_le {n : ℕ} (hn : 1 ≤ n) (K₂ : ℕ)
    (Qtilde : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (step2Protocol hn K₂ Qtilde).maxQueries ≤ 8 * n ^ 2 * K₂ := by
  refine le_trans (QuantumQueryProtocol.maxQueries_seqFin_le _) ?_
  have hrow : ∀ μ : Fin (2 * n),
      (let α := rowPivot hn Qtilde μ
       QuantumQueryProtocol.seqFin fun β : Fin (2 * n) =>
        if h : α = β then QuantumQueryProtocol.pure (Qtilde μ β)
        else (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ α β h) K₂).map fun ω =>
          let zBar : ℝ :=
            (∑ j : Fin K₂, if ω j = {α} then (1 : ℝ) else if ω j = {β} then -1 else 0) /
              (K₂ : ℝ)
          (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β).maxQueries ≤ 4 * n * K₂ := by
    intro μ
    dsimp only
    refine le_trans (QuantumQueryProtocol.maxQueries_seqFin_le _) ?_
    have hcell : ∀ β : Fin (2 * n),
        (if h : rowPivot hn Qtilde μ = β then QuantumQueryProtocol.pure (Qtilde μ β)
        else (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ (rowPivot hn Qtilde μ) β h)
          K₂).map fun ω =>
            let zBar : ℝ :=
              (∑ j : Fin K₂,
                if ω j = {rowPivot hn Qtilde μ} then (1 : ℝ)
                else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
            (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β).maxQueries ≤ 2 * K₂ := by
      intro β
      split_ifs with h
      · simp
      · rw [QuantumQueryProtocol.maxQueries_map, QuantumQueryProtocol.maxQueries_repeatMeasureBell,
            step2Circuit_queryCount]
        omega
    refine le_trans (Finset.sum_le_sum fun β _ => hcell β) ?_
    simp [Finset.sum_const, Fintype.card_fin]
    ring_nf
    exact le_refl _
  refine le_trans (Finset.sum_le_sum fun μ _ => hrow μ) ?_
  simp [Finset.sum_const, Fintype.card_fin]
  ring_nf
  exact le_refl _

/-- Concentration of Step 2: given `|Q̃_{μν} - |Q_{μν}|| ≤ η`, with failure probability
`≤ 8 n² exp(-K₂ η²)`, every entry satisfies `|Q̄_{μβ} - t_μ Q_{μβ}| ≤ 9 η` where
`t_μ = sgn(Q_{μα}) ∈ {±1}`. -/
theorem step2Protocol_failure_le {n K₂ : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q Qtilde : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (hQtilde : ∀ μ ν : Fin (2 * n), abs (Qtilde μ ν - |Q μ ν|) ≤ η) :
    ((step2Protocol hn K₂ Qtilde).run M hM).toOuterMeasure
      {Qbar : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ |
        ∀ μ β : Fin (2 * n),
          |Qbar μ β - (if 0 ≤ Q μ (rowPivot hn Qtilde μ) then (1 : ℝ) else -1) * Q μ β| ≤
            9 * η}ᶜ ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * Real.exp (-(K₂ : ℝ) * η ^ 2)) := by
  let t : Fin (2 * n) → ℝ := fun μ => if 0 ≤ Q μ (rowPivot hn Qtilde μ) then 1 else -1
  have hcell : ∀ μ β : Fin (2 * n),
      ((if h : rowPivot hn Qtilde μ = β then QuantumQueryProtocol.pure (Qtilde μ β)
        else (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ (rowPivot hn Qtilde μ) β h)
          K₂).map fun ω =>
            let zBar : ℝ :=
              (∑ j : Fin K₂,
                if ω j = {rowPivot hn Qtilde μ} then (1 : ℝ)
                else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
            (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β).run M hM).toOuterMeasure
        {x : ℝ | |x - t μ * Q μ β| ≤ 9 * η}ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-(K₂ : ℝ) * η ^ 2)) := by
    intro μ β
    set α := rowPivot hn Qtilde μ
    by_cases hαβ : α = β
    · rw [dite_eq_left hαβ, QuantumQueryProtocol.run_pure]
      have hgood : Qtilde μ β ∈ {x : ℝ | |x - t μ * Q μ β| ≤ 9 * η} := by
        subst hαβ
        have htQ : t μ * Q μ α = |Q μ α| := by
          dsimp only [t]
          split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
        rw [Set.mem_ofPred_eq, htQ]
        linarith [hQtilde μ α]
      have h0 : (PMF.pure (Qtilde μ β)).toOuterMeasure
          {x : ℝ | |x - t μ * Q μ β| ≤ 9 * η}ᶜ = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        simp [hgood]
      rw [h0]
      exact bot_le
    · rw [dite_eq_right hαβ, QuantumQueryProtocol.run_map,
          QuantumQueryProtocol.run_repeatMeasureBell, PMF.toOuterMeasure_map_apply]
      by_cases hsmall : |Q μ β| < 4 * η
      · have hemp :
            ((fun ω : Fin K₂ → Finset (Fin (2 * n)) =>
              (if 0 ≤ (∑ j : Fin K₂,
                  if ω j = {α} then (1 : ℝ) else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
                then (1 : ℝ) else -1) * Qtilde μ β) ⁻¹'
              {x : ℝ | |x - t μ * Q μ β| ≤ 9 * η}ᶜ) = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_not]
          have hQt_le : |Qtilde μ β| ≤ |Q μ β| + η := by
            have h1 := hQtilde μ β
            have h2 := abs_sub_abs_le_abs_sub (Qtilde μ β) |Q μ β|
            rw [abs_abs] at h2
            linarith
          have ht_abs : |t μ| = 1 := by dsimp only [t]; split_ifs <;> norm_num
          have hs_abs : |(if 0 ≤ (∑ j : Fin K₂,
                if ω j = {α} then (1 : ℝ) else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
              then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          calc
            |(if 0 ≤ (∑ j : Fin K₂,
                  if ω j = {α} then (1 : ℝ) else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
                then (1 : ℝ) else -1) * Qtilde μ β - t μ * Q μ β|
                ≤ |(if 0 ≤ (∑ j : Fin K₂,
                    if ω j = {α} then (1 : ℝ) else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
                  then (1 : ℝ) else -1) * Qtilde μ β| + |t μ * Q μ β| := abs_sub _ _
            _ = |Qtilde μ β| + |Q μ β| := by rw [abs_mul, abs_mul, hs_abs, ht_abs, one_mul, one_mul]
            _ ≤ 9 * η := by linarith
        rw [hemp, MeasureTheory.measure_empty]
        exact bot_le
      · push Not at hsmall
        have hα_ge : |Q μ β| - 2 * η ≤ |Q μ α| := by
          have h1 := (abs_le.mp (hQtilde μ β)).1
          have h2 := (abs_le.mp (hQtilde μ α)).2
          have h3 := rowPivot_ge hn Qtilde μ β
          change Qtilde μ β ≤ Qtilde μ α at h3
          linarith
        have hα_half : |Q μ β| / 2 ≤ |Q μ α| := by linarith
        have hα_pos : 0 < |Q μ α| := by linarith
        have hβ_pos : 0 < |Q μ β| := by linarith
        let s : Finset (Fin (2 * n)) → ℝ := fun S =>
          if S = {α} then 1 else if S = {β} then -1 else 0
        have hs : ∀ S, |s S| ≤ 1 := fun S => by dsimp only [s]; split_ifs <;> norm_num
        have hsing_ne : ({α} : Finset (Fin (2 * n))) ≠ {β} := fun h =>
          hαβ (Finset.singleton_injective h)
        let p := (step2Circuit μ α β hαβ).bellPMF M hM
        have hmean : ∑ S : Finset (Fin (2 * n)), (p S).toReal * s S = 2 * Q μ α * Q μ β := by
          have hsupp : ∑ S : Finset (Fin (2 * n)), (p S).toReal * s S =
              ∑ S ∈ ({({α} : Finset (Fin (2 * n))), {β}} : Finset _), (p S).toReal * s S := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
            simp [s, hS.1, hS.2]
          rw [hsupp, Finset.sum_pair hsing_ne]
          simp only [s, ↓reduceIte, hsing_ne.symm, mul_one, mul_neg]
          rw [step2Circuit_bellPMF_left hM hact μ α β hαβ,
              step2Circuit_bellPMF_right hM hact μ α β hαβ]
          ring
        have hvar : ∑ S : Finset (Fin (2 * n)), (p S).toReal * s S ^ 2 =
            Q μ α ^ 2 + Q μ β ^ 2 := by
          have hsupp : ∑ S : Finset (Fin (2 * n)), (p S).toReal * s S ^ 2 =
              ∑ S ∈ ({({α} : Finset (Fin (2 * n))), {β}} : Finset _), (p S).toReal * s S ^ 2 := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
            simp [s, hS.1, hS.2]
          rw [hsupp, Finset.sum_pair hsing_ne]
          simp only [s, ↓reduceIte, hsing_ne.symm, one_pow, neg_sq, mul_one]
          rw [step2Circuit_bellPMF_left hM hact μ α β hαβ,
              step2Circuit_bellPMF_right hM hact μ α β hαβ]
          ring
        let ε : ℝ := 2 * |Q μ α| * |Q μ β|
        have hε_pos : 0 < ε := by positivity
        have hsub :
            ((fun ω : Fin K₂ → Finset (Fin (2 * n)) =>
              (if 0 ≤ (∑ j : Fin K₂, s (ω j)) / (K₂ : ℝ) then (1 : ℝ) else -1) * Qtilde μ β) ⁻¹'
              {x : ℝ | |x - t μ * Q μ β| ≤ 9 * η}ᶜ) ⊆
            {ω : Fin K₂ → Finset (Fin (2 * n)) |
              ε ≤ |(∑ j : Fin K₂, s (ω j)) / (K₂ : ℝ) -
                ∑ S : Finset (Fin (2 * n)), (p S).toReal * s S|} := by
          intro ω hω
          rw [hmean]
          by_contra hlt
          have hlt' : |(∑ j : Fin K₂, s (ω j)) / (K₂ : ℝ) - 2 * Q μ α * Q μ β| < ε :=
            not_le.mp hlt
          set zBar : ℝ := (∑ j : Fin K₂, s (ω j)) / (K₂ : ℝ)
          have hsign_match :
              (if 0 ≤ zBar then (1 : ℝ) else -1) * (t μ * Q μ β) = |Q μ β| := by
            have htQα : t μ * Q μ α = |Q μ α| := by
              dsimp only [t]
              split_ifs with h0
              · rw [one_mul, abs_of_nonneg h0]
              · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
            have hprod_eq : 2 * Q μ α * Q μ β = 2 * |Q μ α| * (t μ * Q μ β) := by
              have ht_sq : t μ * t μ = 1 := by dsimp only [t]; split_ifs <;> norm_num
              calc
                2 * Q μ α * Q μ β = 2 * (t μ * t μ) * (Q μ α * Q μ β) := by
                  rw [ht_sq, mul_one, mul_assoc]
                _ = 2 * (t μ * Q μ α) * (t μ * Q μ β) := by ring
                _ = 2 * |Q μ α| * (t μ * Q μ β) := by rw [htQα]
            by_cases hpos : 0 ≤ t μ * Q μ β
            · have h2eq : 2 * Q μ α * Q μ β = ε := by
                rw [hprod_eq, ← abs_of_nonneg hpos]
                have habs_t : |t μ * Q μ β| = |Q μ β| := by
                  rw [abs_mul]; dsimp only [t]; split_ifs <;> simp
                rw [habs_t]
              have hz_pos : 0 < zBar := by linarith [(abs_lt.mp hlt').1]
              rw [ite_eq_left (le_of_lt hz_pos), one_mul, ← abs_of_nonneg hpos, abs_mul]
              dsimp only [t]; split_ifs <;> simp
            · push Not at hpos
              have h2eq : 2 * Q μ α * Q μ β = -ε := by
                rw [hprod_eq]
                have hneg : t μ * Q μ β = -|Q μ β| := by
                  have habs_t : |t μ * Q μ β| = |Q μ β| := by
                    rw [abs_mul]; dsimp only [t]; split_ifs <;> simp
                  linarith [abs_of_neg hpos]
                rw [hneg]; dsimp only [ε]; ring
              have hz_neg : zBar < 0 := by linarith [(abs_lt.mp hlt').2]
              rw [ite_eq_right (not_le.mpr hz_neg), neg_one_mul]
              have habs_t : |t μ * Q μ β| = |Q μ β| := by
                rw [abs_mul]; dsimp only [t]; split_ifs <;> simp
              linarith [abs_of_neg hpos]
          have hgood : |(if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β - t μ * Q μ β| ≤ 9 * η := by
            let σ : ℝ := if 0 ≤ zBar then 1 else -1
            have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
            have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
            have hfactor : σ * Qtilde μ β - t μ * Q μ β = σ * (Qtilde μ β - |Q μ β|) := by
              calc
                σ * Qtilde μ β - t μ * Q μ β
                    = σ * Qtilde μ β - (σ * σ) * (t μ * Q μ β) := by rw [hσ_sq, one_mul]
                _ = σ * (Qtilde μ β - σ * (t μ * Q μ β)) := by ring
                _ = σ * (Qtilde μ β - |Q μ β|) := by rw [hsign_match]
            rw [hfactor, abs_mul, hσ_abs, one_mul]
            linarith [hQtilde μ β]
          exact hω hgood
        refine le_trans ((Cslib.Probability.PMF.pi (fun _ : Fin K₂ => p)).toOuterMeasure.mono hsub)
          ?_
        refine le_trans (pi_bernstein_le (m := K₂) p s hs hε_pos) ?_
        rw [hvar]
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hsum_sq :
            4 * (Q μ α ^ 2 + Q μ β ^ 2) + 4 * ε = 4 * (|Q μ α| + |Q μ β|) ^ 2 := by
          dsimp only [ε]
          rw [add_sq, sq_abs, sq_abs]
          ring
        have hden_le : 4 * (|Q μ α| + |Q μ β|) ^ 2 ≤ 36 * |Q μ α| ^ 2 := by
          have hle3 : |Q μ α| + |Q μ β| ≤ 3 * |Q μ α| := by linarith
          have hsq := pow_le_pow_left₀ (by positivity) hle3 2
          nlinarith
        have hnum_eq : ε ^ 2 = 4 * |Q μ α| ^ 2 * |Q μ β| ^ 2 := by dsimp only [ε]; ring
        have hden_pos : 0 < 4 * (|Q μ α| + |Q μ β|) ^ 2 := by positivity
        have hfrac : η ^ 2 ≤ ε ^ 2 / (4 * (Q μ α ^ 2 + Q μ β ^ 2) + 4 * ε) := by
          rw [hsum_sq, hnum_eq, le_div_iff₀ hden_pos]
          have hβ_sq : 16 * η ^ 2 ≤ |Q μ β| ^ 2 := by nlinarith
          nlinarith [sq_nonneg |Q μ α|]
        have hK_nn : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg K₂
        have hmul := mul_le_mul_of_nonneg_left hfrac hK_nn
        have hl : -(K₂ : ℝ) * ε ^ 2 / (4 * (Q μ α ^ 2 + Q μ β ^ 2) + 4 * ε) =
            -((K₂ : ℝ) * (ε ^ 2 / (4 * (Q μ α ^ 2 + Q μ β ^ 2) + 4 * ε))) := by ring
        have hr : -(K₂ : ℝ) * η ^ 2 = -((K₂ : ℝ) * η ^ 2) := by ring
        linarith
  have hrow : ∀ μ : Fin (2 * n),
      ((QuantumQueryProtocol.seqFin fun β : Fin (2 * n) =>
        if h : rowPivot hn Qtilde μ = β then QuantumQueryProtocol.pure (Qtilde μ β)
        else (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ (rowPivot hn Qtilde μ) β h)
          K₂).map fun ω =>
            let zBar : ℝ :=
              (∑ j : Fin K₂,
                if ω j = {rowPivot hn Qtilde μ} then (1 : ℝ)
                else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
            (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β).run M hM).toOuterMeasure
        {r : Fin (2 * n) → ℝ | ∀ β, |r β - t μ * Q μ β| ≤ 9 * η}ᶜ ≤
      ENNReal.ofReal (4 * (n : ℝ) * Real.exp (-(K₂ : ℝ) * η ^ 2)) := by
    intro μ
    have hseq := QuantumQueryProtocol.toOuterMeasure_run_seqFin_compl_le hM
      (fun β : Fin (2 * n) =>
        if h : rowPivot hn Qtilde μ = β then QuantumQueryProtocol.pure (Qtilde μ β)
        else (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ (rowPivot hn Qtilde μ) β h)
          K₂).map fun ω =>
            let zBar : ℝ :=
              (∑ j : Fin K₂,
                if ω j = {rowPivot hn Qtilde μ} then (1 : ℝ)
                else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
            (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β)
      (fun β => {x : ℝ | |x - t μ * Q μ β| ≤ 9 * η})
      (fun _ => ENNReal.ofReal (2 * Real.exp (-(K₂ : ℝ) * η ^ 2)))
      (fun β => hcell μ β)
    refine le_trans hseq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast; ring_nf; exact le_refl _
  have houter := QuantumQueryProtocol.toOuterMeasure_run_seqFin_compl_le hM
    (fun μ : Fin (2 * n) =>
      QuantumQueryProtocol.seqFin fun β : Fin (2 * n) =>
        if h : rowPivot hn Qtilde μ = β then QuantumQueryProtocol.pure (Qtilde μ β)
        else (QuantumQueryProtocol.repeatMeasureBell (step2Circuit μ (rowPivot hn Qtilde μ) β h)
          K₂).map fun ω =>
            let zBar : ℝ :=
              (∑ j : Fin K₂,
                if ω j = {rowPivot hn Qtilde μ} then (1 : ℝ)
                else if ω j = {β} then -1 else 0) / (K₂ : ℝ)
            (if 0 ≤ zBar then (1 : ℝ) else -1) * Qtilde μ β)
    (fun μ => {r : Fin (2 * n) → ℝ | ∀ β, |r β - t μ * Q μ β| ≤ 9 * η})
    (fun _ => ENNReal.ofReal (4 * (n : ℝ) * Real.exp (-(K₂ : ℝ) * η ^ 2)))
    hrow
  refine le_trans houter ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast; ring_nf; exact le_refl _

/-! ### 4. Nearest Orthogonal Projection and Step 3 Row-Sign Fixing (`main.tex:331-367`) -/

/-- The real orthogonal group `O(m)` is compact. -/
theorem isCompact_orthogonalGroup (m : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) ⊆
      Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1 := by
    intro Q hQ i _ j _
    have hQQT : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (n := Fin m) (R := ℝ)).mp hQ
    have hdiag := congr_fun (congr_fun hQQT i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    have hle : Q i j ^ 2 ≤ 1 := by
      have h1 : Q i j ^ 2 ≤ ∑ k : Fin m, Q i k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (Q i k)) (Finset.mem_univ j)
      have hsum : ∑ k : Fin m, Q i k ^ 2 = 1 := by
        simpa [sq] using hdiag
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
        {Q : Matrix (Fin m) (Fin m) ℝ | Q * Qᵀ = 1} := by
      ext Q; exact Matrix.mem_orthogonalGroup_iff (n := Fin m) (R := ℝ)
    rw [heq]
    have hcont_tr : Continuous (fun Q : Matrix (Fin m) (Fin m) ℝ => Qᵀ) :=
      continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
    exact isClosed_eq (continuous_id.mul hcont_tr) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_sq_sub_entry {m : ℕ} (Qbar : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    Continuous (fun O : Matrix (Fin m) (Fin m) ℝ => (O i j - Qbar i j) ^ 2) := by
  have h1 : Continuous (fun O : Matrix (Fin m) (Fin m) ℝ => O i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous (fun O : Matrix (Fin m) (Fin m) ℝ => O i j - Qbar i j) :=
    h1.sub continuous_const
  have h3 : Continuous ((fun O : Matrix (Fin m) (Fin m) ℝ => O i j - Qbar i j) *
      (fun O : Matrix (Fin m) (Fin m) ℝ => O i j - Qbar i j)) := h2.mul h2
  have heq : ((fun O : Matrix (Fin m) (Fin m) ℝ => O i j - Qbar i j) *
      (fun O : Matrix (Fin m) (Fin m) ℝ => O i j - Qbar i j)) =
      fun O => (O i j - Qbar i j) ^ 2 := by
    funext O; simp [Pi.mul_apply, sq]
  rwa [heq] at h3

/-- Nearest orthogonal matrix `Q̂ ∈ O(m)` minimizing squared Frobenius distance to `Q̄`. -/
noncomputable def nearestOrthogonal {m : ℕ} (Qbar : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  have hcont : Continuous (fun O : Matrix (Fin m) (Fin m) ℝ =>
      ∑ i : Fin m, ∑ j : Fin m, (O i j - Qbar i j) ^ 2) :=
    continuous_finset_sum_real _ fun i _ => continuous_finset_sum_real _ fun j _ =>
      continuous_sq_sub_entry Qbar i j
  ((isCompact_orthogonalGroup m).exists_isMinOn ⟨1, one_mem _⟩ hcont.continuousOn).choose

theorem nearestOrthogonal_mem {m : ℕ} (Qbar : Matrix (Fin m) (Fin m) ℝ) :
    nearestOrthogonal Qbar ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  have hcont : Continuous (fun O : Matrix (Fin m) (Fin m) ℝ =>
      ∑ i : Fin m, ∑ j : Fin m, (O i j - Qbar i j) ^ 2) :=
    continuous_finset_sum_real _ fun i _ => continuous_finset_sum_real _ fun j _ =>
      continuous_sq_sub_entry Qbar i j
  exact
    ((isCompact_orthogonalGroup m).exists_isMinOn ⟨1, one_mem _⟩ hcont.continuousOn).choose_spec.1

/-- Factor-2 optimality of orthogonal projection:
`‖nearestOrthogonal Q̄ - Q'‖_F ≤ 2 ‖Q̄ - Q'‖_F` for every `Q' ∈ O(m)`. -/
theorem frobenius_nearestOrthogonal_le {m : ℕ} (Qbar Q' : Matrix (Fin m) (Fin m) ℝ)
    (hQ' : Q' ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin m, (nearestOrthogonal Qbar i j - Q' i j) ^ 2) ≤
      2 * Real.sqrt (∑ i : Fin m, ∑ j : Fin m, (Qbar i j - Q' i j) ^ 2) := by
  have hcont : Continuous (fun O : Matrix (Fin m) (Fin m) ℝ =>
      ∑ i : Fin m, ∑ j : Fin m, (O i j - Qbar i j) ^ 2) :=
    continuous_finset_sum_real _ fun i _ => continuous_finset_sum_real _ fun j _ =>
      continuous_sq_sub_entry Qbar i j
  have hmin :=
    ((isCompact_orthogonalGroup m).exists_isMinOn ⟨1, one_mem _⟩ hcont.continuousOn).choose_spec.2
      hQ'
  change ∑ i, ∑ j, (nearestOrthogonal Qbar i j - Qbar i j) ^ 2 ≤
    ∑ i, ∑ j, (Q' i j - Qbar i j) ^ 2 at hmin
  let v : Matrix (Fin m) (Fin m) ℝ → EuclideanSpace ℝ (Fin m × Fin m) :=
    fun A => WithLp.toLp 2 (Function.uncurry A)
  have hnorm : ∀ A B : Matrix (Fin m) (Fin m) ℝ,
      Real.sqrt (∑ i : Fin m, ∑ j : Fin m, (A i j - B i j) ^ 2) = ‖v A - v B‖ := by
    intro A B
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [v, Function.uncurry, Real.norm_eq_abs, sq_abs]
  rw [hnorm, hnorm]
  have hopt : ‖v (nearestOrthogonal Qbar) - v Qbar‖ ≤ ‖v Qbar - v Q'‖ := by
    rw [← hnorm, ← hnorm]
    refine Real.sqrt_le_sqrt ?_
    have hsym : ∑ i : Fin m, ∑ j : Fin m, (Q' i j - Qbar i j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (Qbar i j - Q' i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  calc
    ‖v (nearestOrthogonal Qbar) - v Q'‖
        = ‖(v (nearestOrthogonal Qbar) - v Qbar) + (v Qbar - v Q')‖ := by abel_nf
    _ ≤ ‖v (nearestOrthogonal Qbar) - v Qbar‖ + ‖v Qbar - v Q'‖ := norm_add_le _ _
    _ ≤ 2 * ‖v Qbar - v Q'‖ := by linarith

/-- Canonical unitary lift `M̂ ∈ U(2^n)` of `Q̂ ∈ O(2n)` via Cartan–Dieudonné Householder
lifting. -/
noncomputable def liftOrthogonal {n : ℕ} (Qhat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hQhat : Qhat ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (exists_unitary_conj_majorana_of_mem_orthogonalGroup hQhat).choose

theorem liftOrthogonal_mem_unitaryGroup {n : ℕ} {Qhat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQhat : Qhat ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) :
    liftOrthogonal Qhat hQhat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (exists_unitary_conj_majorana_of_mem_orthogonalGroup hQhat).choose_spec.1

theorem liftOrthogonal_conj_majorana {n : ℕ} {Qhat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQhat : Qhat ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (μ : Fin (2 * n)) :
    liftOrthogonal Qhat hQhat * majorana μ * (liftOrthogonal Qhat hQhat)ᴴ =
      ∑ ν : Fin (2 * n), (Qhat μ ν : ℂ) • majorana ν :=
  (exists_unitary_conj_majorana_of_mem_orthogonalGroup hQhat).choose_spec.2 μ

/-- Row-sign parity subset `P` implementing signs `t : Fin (2 * n) → ℝ` (`t μ ∈ {±1}`) by
conjugation `γ_P γ_μ γ_P† = t_μ γ_μ` (`main.tex:336-352`). -/
noncomputable def rowSignSet {n : ℕ} (t : Fin (2 * n) → ℝ) : Finset (Fin (2 * n)) :=
  let R := Finset.univ.filter fun μ : Fin (2 * n) => t μ = -1
  if Even R.card then R else Rᶜ

theorem majoranaMonomial_rowSignSet_conj {n : ℕ} {t : Fin (2 * n) → ℝ}
    (ht : ∀ μ, t μ = 1 ∨ t μ = -1) (μ : Fin (2 * n)) :
    majoranaMonomial (rowSignSet t) * majorana μ * (majoranaMonomial (rowSignSet t))ᴴ =
      (t μ : ℂ) • majorana μ := by
  classical
  set R := Finset.univ.filter fun ν : Fin (2 * n) => t ν = -1
  by_cases hev : Even R.card
  · have hP : rowSignSet t = R := by
      dsimp only [rowSignSet]
      exact ite_eq_left hev
    rw [hP, majoranaMonomial_conj_majorana]
    congr 1
    rcases ht μ with h1 | hm1
    · have hnotin : μ ∉ R := by simp [R, h1]; norm_num
      rw [ite_eq_right hnotin, Nat.sub_zero, hev.neg_one_pow, h1, Complex.ofReal_one]
    · have hmem : μ ∈ R := by simp [R, hm1]
      have hpos : 0 < R.card := Finset.card_pos.mpr ⟨μ, hmem⟩
      rw [ite_eq_left hmem, hm1, Complex.ofReal_neg, Complex.ofReal_one]
      have hodd : Odd (R.card - 1) := by
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      exact hodd.neg_one_pow
  · have hP : rowSignSet t = Rᶜ := by
      dsimp only [rowSignSet]
      exact ite_eq_right hev
    rw [hP, majoranaMonomial_conj_majorana]
    congr 1
    have hRodd : Odd R.card := Nat.not_even_iff_odd.mp hev
    have hcompl_card : Rᶜ.card = 2 * n - R.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hle : R.card ≤ 2 * n := le_trans (Finset.card_le_univ R) (by simp)
    have hCodd : Odd Rᶜ.card := by
      rw [hcompl_card]; rcases hRodd with ⟨k, hk⟩; exact ⟨n - 1 - k, by omega⟩
    rcases ht μ with h1 | hm1
    · have hmem : μ ∈ Rᶜ := by simp [R, h1]; norm_num
      have hpos : 0 < Rᶜ.card := Finset.card_pos.mpr ⟨μ, hmem⟩
      rw [ite_eq_left hmem, h1, Complex.ofReal_one]
      have hCev : Even (Rᶜ.card - 1) := by
        rcases hCodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      exact hCev.neg_one_pow
    · have hnotin : μ ∉ Rᶜ := by simp [R, hm1]
      rw [ite_eq_right hnotin, Nat.sub_zero, hCodd.neg_one_pow, hm1, Complex.ofReal_neg,
          Complex.ofReal_one]

/-- Step 3 Bell-sampling circuit (`queryCount = 1`, `main.tex:355-360`):
applies `(M̂† M) ⊗ I` to `|Φ_{2^n}⟩` and measures in the Majorana–Bell basis. -/
noncomputable def step3Circuit {n : ℕ}
    (Mhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hMhat : Mhat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) : OracleCircuit n :=
  have hMhat' : Mhatᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
    have h := Matrix.mem_unitaryGroup_iff'.mp hMhat
    rwa [Matrix.star_eq_conjTranspose] at h
  [.fixed (Mhatᴴ ⊗ₖ 1) (kronecker_mem_unitaryGroup hMhat' (one_mem _)), .oracle]

theorem step3Circuit_queryCount {n : ℕ}
    (Mhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hMhat : Mhat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (step3Circuit Mhat hMhat).queryCount = 1 := by
  simp [step3Circuit]

theorem step3Circuit_eval {n : ℕ}
    (Mhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hMhat : Mhat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleCircuit.eval M (step3Circuit Mhat hMhat) = (Mhatᴴ * M) ⊗ₖ 1 := by
  simp only [step3Circuit, OracleCircuit.eval_cons, OracleCircuit.eval_nil, OracleGate.eval_oracle,
    OracleGate.eval_fixed, mul_one]
  rw [← Matrix.mul_kronecker_mul, mul_one]

/-- Born-rule probability of `P` in Step 3 (`main.tex:355-360`):
`Pr[P] = 1 - D(M γ_P, M̂)²`. -/
theorem step3Circuit_bellPMF_apply {n : ℕ}
    {M Mhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hMhat : Mhat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : Finset (Fin (2 * n))) :
    ((step3Circuit Mhat hMhat).bellPMF M hM P).toReal =
      1 - distPhaseInsens (M * majoranaMonomial P) Mhat ^ 2 := by
  rw [(step3Circuit Mhat hMhat).bellPMF_apply_kronecker hM (step3Circuit_eval Mhat hMhat M) P,
      Matrix.transpose_one, mul_one, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hMP : M * majoranaMonomial P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    mul_mem hM (majoranaMonomial_mem_unitaryGroup P)
  rw [distPhaseInsens_symm, distPhaseInsens_sq_eq_one_sub_norm_sq_trace hMhat hMP,
      sub_sub_cancel]
  have hcyc : Matrix.trace ((majoranaMonomial P)ᴴ * (Mhatᴴ * M)) =
      ((-1 : ℂ) ^ (P.card * (P.card - 1) / 2)) *
        Matrix.trace (Mhatᴴ * (M * majoranaMonomial P)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, majoranaMonomial_conjTranspose, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hcyc, mul_left_comm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-! ### 5. Complete Gaussian Learner & Theorem 1 (`thm:m2_learn`, `main.tex:208-211`) -/

/-- Shot count `K₁` for Step 1 of `gaussianLearner`. -/
noncomputable def step1Shots (n : ℕ) (η δ : ℝ) : ℕ :=
  Nat.ceil (16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2) + 1

/-- Shot count `K₂` for Step 2 of `gaussianLearner`. -/
noncomputable def step2Shots (n : ℕ) (η δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2) + 1

/-- Shot count `K₃` for majority-amplified Step 3 of `gaussianLearner` and `hierarchyLearner`. -/
noncomputable def step3Shots (δ : ℝ) : ℕ :=
  Nat.ceil (32 * Real.log (6 / δ)) + 1

/-- Positivity of `step3Shots δ`. -/
theorem step3Shots_pos (δ : ℝ) : 0 < step3Shots δ := by
  dsimp only [step3Shots]; omega

/-- Lower bound `32 log(6 / δ) ≤ step3Shots δ`. -/
theorem le_step3Shots (δ : ℝ) : 32 * Real.log (6 / δ) ≤ (step3Shots δ : ℝ) := by
  dsimp only [step3Shots]; push_cast; linarith [Nat.le_ceil (32 * Real.log (6 / δ))]

/-- Upper bound `step3Shots δ ≤ 32 log(6 / δ) + 2` for `0 < δ ≤ 6`. -/
theorem step3Shots_le {δ : ℝ} (hδ0 : 0 < δ) (hδ6 : δ ≤ 6) :
    (step3Shots δ : ℝ) ≤ 32 * Real.log (6 / δ) + 2 := by
  dsimp only [step3Shots]; push_cast
  have hge : 1 ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; linarith
  linarith [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (Real.log_nonneg hge))]

/-- Adaptive quantum query learner for unknown `M ∈ ℳ₂` (including `𝒢_n`, `main.tex:208-211`).
When `36 n η ≥ 1`, returns `I` in 0 queries (as `D(M, I) ≤ 1 ≤ 36 n η` trivially); otherwise
executes Step 1 (Bell magnitudes), Step 2 (Givens signs), orthogonal projection & lifting, and
majority-amplified Step 3 (row-wise sign fixing). -/
noncomputable def gaussianLearner (n : ℕ) (η δ : ℝ) :
    QuantumQueryProtocol n (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  if hn : 1 ≤ n then
    if 36 * (n : ℝ) * η < 1 then
      (step1Protocol n (step1Shots n η δ)).bind fun Qtilde =>
        (step2Protocol hn (step2Shots n η δ) Qtilde).bind fun Qbar =>
          let Qhat := nearestOrthogonal Qbar
          let Mhat := liftOrthogonal Qhat (nearestOrthogonal_mem Qbar)
          let hMhat := liftOrthogonal_mem_unitaryGroup (nearestOrthogonal_mem Qbar)
          (QuantumQueryProtocol.repeatMeasureBell (step3Circuit Mhat hMhat) (step3Shots δ)).map
            fun ω =>
              let P := empiricalMode ω
              Mhat * (majoranaMonomial P)ᴴ
    else
      QuantumQueryProtocol.pure 1
  else
    QuantumQueryProtocol.pure 1

/-- Query complexity upper bound for `gaussianLearner`: `O((n / η)² (log(n / δ) + 1))`,
matching `Õ((n / η)²)` (`main.tex:209-211`). -/
theorem gaussianLearner_maxQueries_le {n : ℕ} (hn : 1 ≤ n) {η δ : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((gaussianLearner n η δ).maxQueries : ℝ) ≤
      512 * ((n : ℝ) / η) ^ 2 * (Real.log ((n : ℝ) / δ) + 1) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd_ge : (1 : ℝ) ≤ (n : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog_nd_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg hnd_ge
  rw [gaussianLearner, dite_eq_left hn]
  split_ifs with hsmall
  · set prot :=
      (step1Protocol n (step1Shots n η δ)).bind fun Qtilde =>
        (step2Protocol hn (step2Shots n η δ) Qtilde).bind fun Qbar =>
          let Qhat := nearestOrthogonal Qbar
          let Mhat := liftOrthogonal Qhat (nearestOrthogonal_mem Qbar)
          let hMhat := liftOrthogonal_mem_unitaryGroup (nearestOrthogonal_mem Qbar)
          (QuantumQueryProtocol.repeatMeasureBell (step3Circuit Mhat hMhat) (step3Shots δ)).map
            fun ω =>
              let P := empiricalMode ω
              Mhat * (majoranaMonomial P)ᴴ
    set q : ℕ := prot.maxQueries
    have hbind1 : q ≤ (step1Protocol n (step1Shots n η δ)).maxQueries +
        (8 * n ^ 2 * step2Shots n η δ + step3Shots δ) :=
      QuantumQueryProtocol.maxQueries_bind_le
        (step1Protocol n (step1Shots n η δ))
        (fun Qtilde =>
          (step2Protocol hn (step2Shots n η δ) Qtilde).bind fun Qbar =>
            let Qhat := nearestOrthogonal Qbar
            let Mhat := liftOrthogonal Qhat (nearestOrthogonal_mem Qbar)
            let hMhat := liftOrthogonal_mem_unitaryGroup (nearestOrthogonal_mem Qbar)
            (QuantumQueryProtocol.repeatMeasureBell (step3Circuit Mhat hMhat) (step3Shots δ)).map
              fun ω =>
                let P := empiricalMode ω
                Mhat * (majoranaMonomial P)ᴴ)
        (8 * n ^ 2 * step2Shots n η δ + step3Shots δ)
        (fun Qtilde => by
          refine le_trans (QuantumQueryProtocol.maxQueries_bind_le
            (step2Protocol hn (step2Shots n η δ) Qtilde) _ (step3Shots δ) (fun Qbar => ?_))
            (Nat.add_le_add_right (step2Protocol_maxQueries_le hn _ _) _)
          rw [QuantumQueryProtocol.maxQueries_map,
              QuantumQueryProtocol.maxQueries_repeatMeasureBell,
              step3Circuit_queryCount, mul_one])
    have hq_nat :
        q ≤ 4 * n * step1Shots n η δ + 8 * n ^ 2 * step2Shots n η δ + step3Shots δ := by
      have h1 := step1Protocol_maxQueries_le n (step1Shots n η δ)
      omega
    have hq_r :
        (q : ℝ) ≤
          4 * (n : ℝ) * (step1Shots n η δ : ℝ) +
          8 * (n : ℝ) ^ 2 * (step2Shots n η δ : ℝ) + (step3Shots δ : ℝ) := by
      exact_mod_cast hq_nat
    have hlog24 : Real.log (24 * (n : ℝ) ^ 2 / δ) ≤ 2 * Real.log ((n : ℝ) / δ) + 4 := by
      have h24 : 24 * (n : ℝ) ^ 2 / δ ≤ 24 * ((n : ℝ) / δ) ^ 2 := by
        rw [div_pow, mul_div_assoc']
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith
      have h1 : Real.log (24 * (n : ℝ) ^ 2 / δ) ≤ Real.log (24 * ((n : ℝ) / δ) ^ 2) :=
        Real.log_le_log (by positivity) h24
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h24_lt : (24 : ℝ) ≤ Real.exp 4 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs; linarith
      have hl24 : Real.log 24 ≤ 4 := by
        rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) h24_lt
      linarith
    have hlog6 : Real.log (6 / δ) ≤ Real.log ((n : ℝ) / δ) + 2 := by
      have h6 : 6 / δ ≤ 6 * ((n : ℝ) / δ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ0)
      have h1 : Real.log (6 / δ) ≤ Real.log (6 * ((n : ℝ) / δ)) :=
        Real.log_le_log (by positivity) h6
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have h6_lt : (6 : ℝ) ≤ Real.exp 2 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs; linarith
      have hl6 : Real.log 6 ≤ 2 := by
        rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) h6_lt
      linarith
    have hK1 : (step1Shots n η δ : ℝ) ≤ 16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2 + 2 := by
      dsimp only [step1Shots]
      push_cast
      have hnn : 0 ≤ 16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2 := by
        have hge : 1 ≤ 24 * (n : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hge)) (sq_nonneg η)
      linarith [Nat.ceil_lt_add_one hnn]
    have hK2 : (step2Shots n η δ : ℝ) ≤ Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2 + 2 := by
      dsimp only [step2Shots]
      push_cast
      have hnn : 0 ≤ Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2 := by
        have hge : 1 ≤ 24 * (n : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        exact div_nonneg (Real.log_nonneg hge) (sq_nonneg η)
      linarith [Nat.ceil_lt_add_one hnn]
    have hK3 : (step3Shots δ : ℝ) ≤ 32 * Real.log (6 / δ) + 2 := by
      dsimp only [step3Shots]
      push_cast
      have hnn : 0 ≤ 32 * Real.log (6 / δ) := by
        have hge : 1 ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg hge)
      linarith [Nat.ceil_lt_add_one hnn]
    have hdiv_ge : 36 ≤ (n : ℝ) / η := by
      rw [le_div_iff₀ hη]; nlinarith
    have hη_le : η ≤ 1 := by nlinarith
    have hη2_le : η ^ 2 ≤ 1 := by nlinarith
    have h1_le_nd2 : 1 ≤ ((n : ℝ) / η) ^ 2 := by nlinarith
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn2_le_nd2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) / η) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hη)]; nlinarith [sq_nonneg (n : ℝ)]
    have hlog24_nn : 0 ≤ Real.log (24 * (n : ℝ) ^ 2 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
    have h1 : 4 * (n : ℝ) * (step1Shots n η δ : ℝ) ≤
        64 * ((n : ℝ) / η) ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ) + 8 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      have hlead : 4 * (n : ℝ) * (16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2) ≤
          64 * ((n : ℝ) / η) ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ) := by
        rw [div_pow]
        have heq1 : 4 * (n : ℝ) * (16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2) =
            64 * ((n : ℝ) / η ^ 2) * Real.log (24 * (n : ℝ) ^ 2 / δ) := by ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn_le_n2 (sq_nonneg η))
            (by norm_num)) hlog24_nn
      linarith [hmul, hlead, hn_le_n2]
    have h2 : 8 * (n : ℝ) ^ 2 * (step2Shots n η δ : ℝ) ≤
        8 * ((n : ℝ) / η) ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ) + 16 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ) ^ 2)
      rw [div_pow]
      have heq : 8 * (n : ℝ) ^ 2 * (Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2) =
          8 * ((n : ℝ) ^ 2 / η ^ 2) * Real.log (24 * (n : ℝ) ^ 2 / δ) := by ring
      linarith
    have hL_bound : 72 * ((n : ℝ) / η) ^ 2 * Real.log (24 * (n : ℝ) ^ 2 / δ) ≤
        144 * ((n : ℝ) / η) ^ 2 * Real.log ((n : ℝ) / δ) + 288 * ((n : ℝ) / η) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlog24
        (by positivity : (0 : ℝ) ≤ 72 * ((n : ℝ) / η) ^ 2)
      linarith
    have h3 : (step3Shots δ : ℝ) ≤
        32 * ((n : ℝ) / η) ^ 2 * Real.log ((n : ℝ) / δ) + 66 * ((n : ℝ) / η) ^ 2 := by
      have hlog_mul : Real.log ((n : ℝ) / δ) ≤ ((n : ℝ) / η) ^ 2 * Real.log ((n : ℝ) / δ) :=
        le_mul_of_one_le_left hlog_nd_nn h1_le_nd2
      linarith [hK3, hlog6, hlog_mul, h1_le_nd2]
    have hprod_nn : 0 ≤ ((n : ℝ) / η) ^ 2 * Real.log ((n : ℝ) / δ) :=
      mul_nonneg (sq_nonneg _) hlog_nd_nn
    have hsq_nn : 0 ≤ ((n : ℝ) / η) ^ 2 := sq_nonneg _
    linarith [hq_r, h1, h2, h3, hL_bound, hn2_le_nd2, hprod_nn, hsq_nn]
  · simp only [QuantumQueryProtocol.maxQueries_pure, Nat.cast_zero]
    positivity

/-- **Theorem 1** (`thm:m2_learn`, `main.tex:208-211`) for all extended Gaussian unitaries
`M ∈ ℳ₂`: `gaussianLearner n η δ` outputs a unitary `M' ∈ U(2^n)` with
`D(M, M') ≤ 36 n η` (hence `≤ 36 n³ η`) with probability `≥ 1 - δ`, using at most
`512 (n / η)² (log(n / δ) + 1)` queries. -/
theorem thm_m2_learn {n : ℕ} (hn : 1 ≤ n) {η δ : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM2 : M ∈ matchgateHierarchy n 2) :
    let hM := mem_unitaryGroup_of_mem_matchgateHierarchy hM2
    1 - δ ≤
      (((gaussianLearner n η δ).run M hM).toOuterMeasure
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 36 * (n : ℝ) * η}).toReal ∧
    ((gaussianLearner n η δ).maxQueries : ℝ) ≤
      512 * ((n : ℝ) / η) ^ 2 * (Real.log ((n : ℝ) / δ) + 1) := by
  intro hM
  refine ⟨?_, gaussianLearner_maxQueries_le hn hη hδ0 hδ1⟩
  let good : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧ distPhaseInsens M M' ≤ 36 * (n : ℝ) * η}
  suffices hfail : ((gaussianLearner n η δ).run M hM).toOuterMeasure goodᶜ ≤ ENNReal.ofReal δ by
    have hcompl := toOuterMeasure_toReal_add_compl ((gaussianLearner n η δ).run M hM) good
    have hle : (((gaussianLearner n η δ).run M hM).toOuterMeasure goodᶜ).toReal ≤ δ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail
      rwa [ENNReal.toReal_ofReal (le_of_lt hδ0)] at h1
    linarith
  rw [gaussianLearner, dite_eq_left hn]
  split_ifs with hsmall
  · rcases (mem_matchgateHierarchy_two_iff_orthogonal M).mp hM2 with ⟨_, Q, hQ, hact⟩
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfail1 :
        ((step1Protocol n (step1Shots n η δ)).run M hM).toOuterMeasure
          {Qtilde | ∀ μ ν, abs (Qtilde μ ν - |Q μ ν|) ≤ η}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
      refine le_trans (step1Protocol_failure_le hη hM hact) (ENNReal.ofReal_le_ofReal ?_)
      have hK1_ge : 16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2 ≤ (step1Shots n η δ : ℝ) := by
        dsimp only [step1Shots]
        push_cast
        linarith [Nat.le_ceil (16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2)]
      have hexp_le : -(step1Shots n η δ : ℝ) * η ^ 2 / 16 ≤ -Real.log (24 * (n : ℝ) ^ 2 / δ) := by
        have hmul := mul_le_mul_of_nonneg_right hK1_ge (sq_nonneg η)
        have hne : η ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hη)
        rw [div_mul_cancel₀ _ hne] at hmul
        linarith
      have h24_pos : 0 < 24 * (n : ℝ) ^ 2 / δ := by positivity
      have hexp_bound : Real.exp (-(step1Shots n η δ : ℝ) * η ^ 2 / 16) ≤
          δ / (24 * (n : ℝ) ^ 2) := by
        calc
          Real.exp (-(step1Shots n η δ : ℝ) * η ^ 2 / 16)
              ≤ Real.exp (-Real.log (24 * (n : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr hexp_le
          _ = (24 * (n : ℝ) ^ 2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h24_pos]
          _ = δ / (24 * (n : ℝ) ^ 2) := inv_div _ _
      have hmul := mul_le_mul_of_nonneg_left hexp_bound (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ) ^ 2)
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      have heq : 8 * (n : ℝ) ^ 2 * (δ / (24 * (n : ℝ) ^ 2)) = δ / 3 := by field_simp [hne]; ring
      linarith
    rw [QuantumQueryProtocol.run_bind]
    refine le_trans (toOuterMeasure_bind_failure_le
      ((step1Protocol n (step1Shots n η δ)).run M hM) _
      {Qtilde | ∀ μ ν, abs (Qtilde μ ν - |Q μ ν|) ≤ η}
      goodᶜ (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) ?_) ?_
    · intro Qtilde _ hQtilde
      let t : Fin (2 * n) → ℝ := fun μ => if 0 ≤ Q μ (rowPivot hn Qtilde μ) then 1 else -1
      have ht : ∀ μ, t μ = 1 ∨ t μ = -1 := fun μ => by dsimp only [t]; split_ifs <;> simp
      have hfail2 :
          ((step2Protocol hn (step2Shots n η δ) Qtilde).run M hM).toOuterMeasure
            {Qbar | ∀ μ β, |Qbar μ β - t μ * Q μ β| ≤ 9 * η}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
        refine le_trans (step2Protocol_failure_le hn hη hM hact hQtilde)
          (ENNReal.ofReal_le_ofReal ?_)
        have hK2_ge : Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2 ≤ (step2Shots n η δ : ℝ) := by
          dsimp only [step2Shots]
          push_cast
          linarith [Nat.le_ceil (Real.log (24 * (n : ℝ) ^ 2 / δ) / η ^ 2)]
        have hexp_le : -(step2Shots n η δ : ℝ) * η ^ 2 ≤ -Real.log (24 * (n : ℝ) ^ 2 / δ) := by
          have hmul := mul_le_mul_of_nonneg_right hK2_ge (sq_nonneg η)
          have hne : η ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hη)
          rw [div_mul_cancel₀ _ hne] at hmul
          linarith
        have h24_pos : 0 < 24 * (n : ℝ) ^ 2 / δ := by positivity
        have hexp_bound : Real.exp (-(step2Shots n η δ : ℝ) * η ^ 2) ≤
            δ / (24 * (n : ℝ) ^ 2) := by
          calc
            Real.exp (-(step2Shots n η δ : ℝ) * η ^ 2)
                ≤ Real.exp (-Real.log (24 * (n : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr hexp_le
            _ = (24 * (n : ℝ) ^ 2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h24_pos]
            _ = δ / (24 * (n : ℝ) ^ 2) := inv_div _ _
        have hmul := mul_le_mul_of_nonneg_left hexp_bound
          (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ) ^ 2)
        have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
        have heq : 8 * (n : ℝ) ^ 2 * (δ / (24 * (n : ℝ) ^ 2)) = δ / 3 := by field_simp [hne]; ring
        linarith
      rw [QuantumQueryProtocol.run_bind]
      refine le_trans (toOuterMeasure_bind_failure_le
        ((step2Protocol hn (step2Shots n η δ) Qtilde).run M hM) _
        {Qbar | ∀ μ β, |Qbar μ β - t μ * Q μ β| ≤ 9 * η}
        goodᶜ (ENNReal.ofReal (δ / 3)) ?_) (add_le_add hfail2 (le_refl _))
      intro Qbar _ hQbar
      set Qhat := nearestOrthogonal Qbar
      have hQhat_mem := nearestOrthogonal_mem Qbar
      set Mhat := liftOrthogonal Qhat hQhat_mem
      have hMhat := liftOrthogonal_mem_unitaryGroup hQhat_mem
      let Qt : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun μ ν => t μ * Q μ ν
      have hQt_mem : Qt ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff]
        have hQQT : Q * Qᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff (n := Fin (2 * n)) (R := ℝ)).mp hQ
        ext μ ν
        have hij := congr_fun (congr_fun hQQT μ) ν
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij ⊢
        simp only [Qt]
        have hfactor : ∑ k : Fin (2 * n), t μ * Q μ k * (t ν * Q ν k) =
            t μ * t ν * ∑ k : Fin (2 * n), Q μ k * Q ν k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfactor, hij]
        by_cases hμν : μ = ν
        · subst hμν
          rcases ht μ with h1 | hm1
          · simp [h1]
          · simp [hm1]
        · simp [hμν]
      let P : Finset (Fin (2 * n)) := rowSignSet t
      have hMP_mem : M * majoranaMonomial P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
        mul_mem hM (majoranaMonomial_mem_unitaryGroup P)
      have hMP_act : ∀ μ : Fin (2 * n),
          (M * majoranaMonomial P) * majorana μ * (M * majoranaMonomial P)ᴴ =
            ∑ ν : Fin (2 * n), (Qt μ ν : ℂ) • majorana ν := by
        intro μ
        rw [Matrix.conjTranspose_mul]
        calc
          M * majoranaMonomial P * majorana μ * ((majoranaMonomial P)ᴴ * Mᴴ)
              = M * (majoranaMonomial P * majorana μ * (majoranaMonomial P)ᴴ) * Mᴴ := by
                simp only [Matrix.mul_assoc]
          _ = M * ((t μ : ℂ) • majorana μ) * Mᴴ := by rw [majoranaMonomial_rowSignSet_conj ht μ]
          _ = (t μ : ℂ) • (M * majorana μ * Mᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = ∑ ν : Fin (2 * n), (Qt μ ν : ℂ) • majorana ν := by
                rw [hact μ, Finset.smul_sum]
                refine Finset.sum_congr rfl fun ν _ => by
                  rw [smul_smul, ← Complex.ofReal_mul]
      have hdist_MP : distPhaseInsens (M * majoranaMonomial P) Mhat ≤ 18 * (n : ℝ) * η := by
        have hdet := distPhaseInsens_le_half_frobenius_of_conj_majorana hMP_mem hMhat hMP_act
          (liftOrthogonal_conj_majorana hQhat_mem)
        have hsym : ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Qt μ ν - Qhat μ ν) ^ 2 =
            ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Qhat μ ν - Qt μ ν) ^ 2 :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
        have hfrob_proj := frobenius_nearestOrthogonal_le Qbar Qt hQt_mem
        have hfrob_bar :
            Real.sqrt (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Qbar μ ν - Qt μ ν) ^ 2) ≤
              18 * (n : ℝ) * η := by
          have hsum_le :
              ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Qbar μ ν - Qt μ ν) ^ 2 ≤
                (18 * (n : ℝ) * η) ^ 2 := by
            have hcell : ∀ μ ν : Fin (2 * n), (Qbar μ ν - Qt μ ν) ^ 2 ≤ (9 * η) ^ 2 := fun μ ν => by
              have h1 := hQbar μ ν
              change |Qbar μ ν - Qt μ ν| ≤ 9 * η at h1
              rw [← sq_abs (Qbar μ ν - Qt μ ν)]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            calc
              ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Qbar μ ν - Qt μ ν) ^ 2
                  ≤ ∑ _μ : Fin (2 * n), ∑ _ν : Fin (2 * n), (9 * η) ^ 2 :=
                    Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hcell μ ν
              _ = (18 * (n : ℝ) * η) ^ 2 := by
                    simp [Finset.sum_const, Fintype.card_fin]
                    ring
          calc
            Real.sqrt (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Qbar μ ν - Qt μ ν) ^ 2)
                ≤ Real.sqrt ((18 * (n : ℝ) * η) ^ 2) := Real.sqrt_le_sqrt hsum_le
            _ = 18 * (n : ℝ) * η := Real.sqrt_sq (by positivity)
        rw [hsym] at hdet
        linarith
      have hprob_P : (3 / 4 : ℝ) ≤ ((step3Circuit Mhat hMhat).bellPMF M hM P).toReal := by
        rw [step3Circuit_bellPMF_apply hM hMhat P]
        have hhalf : distPhaseInsens (M * majoranaMonomial P) Mhat ≤ 1 / 2 := by linarith
        have hsq : distPhaseInsens (M * majoranaMonomial P) Mhat ^ 2 ≤ 1 / 4 := by
          nlinarith [distPhaseInsens_nonneg (M * majoranaMonomial P) Mhat]
        linarith
      rw [QuantumQueryProtocol.run_map, QuantumQueryProtocol.run_repeatMeasureBell,
          PMF.toOuterMeasure_map_apply]
      have hsub :
          ((fun ω : Fin (step3Shots δ) → Finset (Fin (2 * n)) =>
              Mhat * (majoranaMonomial (empiricalMode ω))ᴴ) ⁻¹' goodᶜ) ⊆
          {ω : Fin (step3Shots δ) → Finset (Fin (2 * n)) | empiricalMode ω ≠ P} := by
        intro ω hω heq
        apply hω
        change Mhat * (majoranaMonomial (empiricalMode ω))ᴴ ∈ Matrix.unitaryGroup _ ℂ ∧
          distPhaseInsens M (Mhat * (majoranaMonomial (empiricalMode ω))ᴴ) ≤ 36 * (n : ℝ) * η
        rw [heq]
        have hP_u : (majoranaMonomial P)ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_conjTranspose]
          have h := Matrix.mem_unitaryGroup_iff'.mp (majoranaMonomial_mem_unitaryGroup P)
          rwa [Matrix.star_eq_conjTranspose] at h
        refine ⟨mul_mem hMhat hP_u, ?_⟩
        have hinv : distPhaseInsens M (Mhat * (majoranaMonomial P)ᴴ) =
            distPhaseInsens (M * majoranaMonomial P) Mhat := by
          have h1 := distPhaseInsens_mul_right_unitary (majoranaMonomial_mem_unitaryGroup P)
            hM (mul_mem hMhat hP_u)
          have hP_mul : (majoranaMonomial P)ᴴ * majoranaMonomial P = 1 := by
            have h := Matrix.mem_unitaryGroup_iff'.mp (majoranaMonomial_mem_unitaryGroup P)
            rwa [Matrix.star_eq_conjTranspose] at h
          rw [Matrix.mul_assoc, hP_mul, mul_one] at h1
          exact h1.symm
        rw [hinv]
        have hnη : 0 ≤ (n : ℝ) * η := by positivity
        linarith
      refine le_trans ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub) ?_
      have hmaj := majority_mode_amplification (m := step3Shots δ) (by dsimp [step3Shots]; omega)
        ((step3Circuit Mhat hMhat).bellPMF M hM) hprob_P
      refine le_trans hmaj (ENNReal.ofReal_le_ofReal ?_)
      have hK3_ge : 32 * Real.log (6 / δ) ≤ (step3Shots δ : ℝ) := by
        dsimp only [step3Shots]; push_cast; linarith [Nat.le_ceil (32 * Real.log (6 / δ))]
      have hexp_le : -(step3Shots δ : ℝ) / 32 ≤ -Real.log (6 / δ) := by linarith
      have h6_pos : 0 < 6 / δ := by positivity
      have hexp_b : Real.exp (-(step3Shots δ : ℝ) / 32) ≤ δ / 6 := by
        calc
          Real.exp (-(step3Shots δ : ℝ) / 32)
              ≤ Real.exp (-Real.log (6 / δ)) := Real.exp_le_exp.mpr hexp_le
          _ = (6 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h6_pos]
          _ = δ / 6 := inv_div _ _
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine le_trans (add_le_add hfail1 (le_refl _)) ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hsmall
    rw [QuantumQueryProtocol.run_pure, PMF.toOuterMeasure_pure_apply]
    have h1good : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈ good := by
      refine ⟨one_mem _, ?_⟩
      have hd1 : distPhaseInsens M 1 ≤ 1 := by
        have hsq := distPhaseInsens_sq_eq_one_sub_norm_sq_trace hM (one_mem _)
        have hle : distPhaseInsens M 1 ^ 2 ≤ 1 := by
          linarith [sq_nonneg ‖(2 ^ n : ℂ)⁻¹ * (Mᴴ * 1).trace‖]
        nlinarith [distPhaseInsens_nonneg M 1]
      linarith
    simp [h1good]

/-- **Theorem 1** (`thm:m2_learn`, `main.tex:208-211`) stated directly for Fermionic Gaussian
operations `M ∈ 𝒢_n` with the paper's `O(n³ η)` error scaling. -/
theorem thm_gaussian_learn {n : ℕ} (hn : 1 ≤ n) {η δ : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hMG : M ∈ gaussianGroup n) :
    let hM := mem_unitaryGroup_of_mem_matchgateHierarchy
      (gaussianGroup_subset_matchgateHierarchy_two n hMG)
    1 - δ ≤
      (((gaussianLearner n η δ).run M hM).toOuterMeasure
        {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
          distPhaseInsens M M' ≤ 36 * (n : ℝ) ^ 3 * η}).toReal ∧
    ((gaussianLearner n η δ).maxQueries : ℝ) ≤
      512 * ((n : ℝ) / η) ^ 2 * (Real.log ((n : ℝ) / δ) + 1) := by
  intro hM
  have hM2 := gaussianGroup_subset_matchgateHierarchy_two n hMG
  rcases thm_m2_learn hn hη hδ0 hδ1 hM2 with ⟨hprob, hq⟩
  refine ⟨?_, hq⟩
  have hsub :
      {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        distPhaseInsens M M' ≤ 36 * (n : ℝ) * η} ⊆
      {M' | M' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        distPhaseInsens M M' ≤ 36 * (n : ℝ) ^ 3 * η} := by
    rintro M' ⟨hU, hd⟩
    refine ⟨hU, ?_⟩
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hmono := ((gaussianLearner n η δ).run M hM).toOuterMeasure.mono hsub
  have htoReal := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmono
  exact le_trans hprob htoReal

end Papers.arxiv_2407_12649
