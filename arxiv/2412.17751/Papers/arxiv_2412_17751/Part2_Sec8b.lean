module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v2),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Part2_Sec7b
public import Papers.arxiv_2412_17751.Part2_Sec8a

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 8 (Part B): Theorem 8.2 (Noisy SNAGT)

Formalizes the noisy semi-non-adaptive group testing (SNAGT) theorem of Section 8
(`main.tex:1338-1352`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi Bidokhti,
*"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v2`):

1. **Randomized noisy performance functionals** (`noisyRandomizedExpectedTests`,
   `noisyRandomizedErrorProb`): averages of `noisyAdaptiveExpectedTests` and
   `noisyAdaptiveErrorProb` over a finite randomization distribution `ρ : PMF R`, together with
   nonnegativity and noiseless (`δ = 0`) specialization identities.
2. **Finite-sample Noisy SNAGT repetition wrapper** (`theorem_noisy_snagt_wrapper`): averaging
   `noisyAdaptiveErrorProb_repeatSNAGT_le` and `noisyAdaptiveExpectedTests_repeatSNAGT_le` over
   random coins `r ~ ρ` for any randomized SNAGT scheme with uniform horizon bound `H`.
3. **Theorem 8.2** (`theorem_noisy_snagt`, `main.tex:1340-1342`): for any hypergraph sequence with
   $n_m \to \infty$, $u_m \ge 1$ eventually, and $\Pr_{e \sim \mathcal{D}_m}(|e| > u_m) = o(1 /
   n_m)$,
   there is a universal constant $C > 0$ (independent of the noise sequence $\delta_m \in [0, 1/2)$)
   such that repeating each test of the NATAS SNAGT scheme
   $O(\log(u_m n_m) / (1 - 2\delta_m)^2)$ times with majority voting achieves vanishing error
   probability and
   $C \cdot \frac{\log(u_m n_m)}{(1 - 2\delta_m)^2} (u_m H(X_m) + u_m \log n_m)$
   expected tests.
4. **Non-vacuity witness** (`part2_sec8b_nonvacuity_witness`): concrete finite-sample instantiation
   of `theorem_noisy_snagt_wrapper` on `fig1Prior` (`Fin 5`) with `δ = 1 / 10`, `ℓ = 5`, and
   `natasRandomizedSNAGT fig1Prior 4 4 8 2 (by decide)`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_17751

open scoped BigOperators ENNReal Topology

open ProbabilityTheory InformationTheory QueryComplexity Filter

/-! ### Randomized Noisy Performance Functionals -/

section RandomizedNoisy

variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]

/-- Expected number of tests of a randomized adaptive group testing scheme `(ρ, T)` under
hypergraph prior `𝒟` and symmetric binary flip noise `δ`. -/
def noisyRandomizedExpectedTests (𝒟 : HypergraphPrior V) (δ : ℝ) (ρ : PMF R)
    (T : R → AdaptiveAlgorithm V) : ℝ :=
  ∑ r : R, (ρ r).toReal * noisyAdaptiveExpectedTests 𝒟 δ (T r)

/-- Definitional unfolding of `noisyRandomizedExpectedTests`. -/
lemma noisyRandomizedExpectedTests_def (𝒟 : HypergraphPrior V) (δ : ℝ) (ρ : PMF R)
    (T : R → AdaptiveAlgorithm V) :
    noisyRandomizedExpectedTests 𝒟 δ ρ T =
      ∑ r : R, (ρ r).toReal * noisyAdaptiveExpectedTests 𝒟 δ (T r) := by rfl

/-- Error probability of a randomized adaptive group testing scheme `(ρ, T)` under hypergraph
prior `𝒟` and symmetric binary flip noise `δ`. -/
def noisyRandomizedErrorProb (𝒟 : HypergraphPrior V) (δ : ℝ) (ρ : PMF R)
    (T : R → AdaptiveAlgorithm V) : ℝ :=
  ∑ r : R, (ρ r).toReal * noisyAdaptiveErrorProb 𝒟 δ (T r)

/-- Definitional unfolding of `noisyRandomizedErrorProb`. -/
lemma noisyRandomizedErrorProb_def (𝒟 : HypergraphPrior V) (δ : ℝ) (ρ : PMF R)
    (T : R → AdaptiveAlgorithm V) :
    noisyRandomizedErrorProb 𝒟 δ ρ T =
      ∑ r : R, (ρ r).toReal * noisyAdaptiveErrorProb 𝒟 δ (T r) := by rfl

omit [Fintype V] in
private lemma noisySuccessProb_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V, noisySuccessProb δ e T ≤ 1
  | .leaf S => by simp only [noisySuccessProb_leaf]; split_ifs <;> norm_num
  | .node Q cont => by
      rw [noisySuccessProb_node]
      have h1 := noisySuccessProb_le_one hδ0 hδ1 e (cont (groupOracle (edgeIndicator e) Q))
      have h2 := noisySuccessProb_le_one hδ0 hδ1 e (cont (!groupOracle (edgeIndicator e) Q))
      nlinarith

omit [Fintype V] in
private lemma noisyExpectedCost_nonneg_aux {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V, 0 ≤ noisyExpectedCost δ e T
  | .leaf _ => by simp
  | .node Q cont => by
      rw [noisyExpectedCost_node]
      have h1 := noisyExpectedCost_nonneg_aux hδ0 hδ1 e (cont (groupOracle (edgeIndicator e) Q))
      have h2 := noisyExpectedCost_nonneg_aux hδ0 hδ1 e (cont (!groupOracle (edgeIndicator e) Q))
      nlinarith

/-- Nonnegativity of `noisyAdaptiveErrorProb` for any flip probability `δ ∈ [0, 1]`. -/
lemma noisyAdaptiveErrorProb_nonneg (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (T : AdaptiveAlgorithm V) :
    0 ≤ noisyAdaptiveErrorProb 𝒟 δ T := by
  change 0 ≤ noisyTreeErrorProb 𝒟 δ T
  rw [noisyTreeErrorProb_def, noisyTreeSuccessProb_def]
  have hle : ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e T ≤ 1 := by
    calc
      ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e T
          ≤ ∑ e : Finset V, (𝒟 e).toReal * 1 :=
            Finset.sum_le_sum fun e _ ↦
              mul_le_mul_of_nonneg_left (noisySuccessProb_le_one hδ0 hδ1 e T) ENNReal.toReal_nonneg
      _ = ∑ e : Finset V, (𝒟 e).toReal := by simp
      _ = 1 := 𝒟.sum_toReal_eq_one
  linarith

/-- Nonnegativity of `noisyAdaptiveExpectedTests` for any flip probability `δ ∈ [0, 1]`. -/
lemma noisyAdaptiveExpectedTests_nonneg (𝒟 : HypergraphPrior V) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : AdaptiveAlgorithm V) :
    0 ≤ noisyAdaptiveExpectedTests 𝒟 δ T := by
  change 0 ≤ noisyTreeExpectedCost 𝒟 δ T
  rw [noisyTreeExpectedCost_def]
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg ENNReal.toReal_nonneg (noisyExpectedCost_nonneg_aux hδ0 hδ1 e T)

/-- Nonnegativity of `noisyRandomizedErrorProb` for any flip probability `δ ∈ [0, 1]`. -/
lemma noisyRandomizedErrorProb_nonneg (𝒟 : HypergraphPrior V) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ρ : PMF R) (T : R → AdaptiveAlgorithm V) :
    0 ≤ noisyRandomizedErrorProb 𝒟 δ ρ T := by
  rw [noisyRandomizedErrorProb_def]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg ENNReal.toReal_nonneg (noisyAdaptiveErrorProb_nonneg 𝒟 hδ0 hδ1 (T r))

/-- Nonnegativity of `noisyRandomizedExpectedTests` for any flip probability `δ ∈ [0, 1]`. -/
lemma noisyRandomizedExpectedTests_nonneg (𝒟 : HypergraphPrior V) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ρ : PMF R) (T : R → AdaptiveAlgorithm V) :
    0 ≤ noisyRandomizedExpectedTests 𝒟 δ ρ T := by
  rw [noisyRandomizedExpectedTests_def]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg ENNReal.toReal_nonneg (noisyAdaptiveExpectedTests_nonneg 𝒟 hδ0 hδ1 (T r))

/-- At zero noise `δ = 0`, `noisyRandomizedExpectedTests` equals the noiseless randomized
expected test count. -/
lemma noisyRandomizedExpectedTests_zero (𝒟 : HypergraphPrior V) (ρ : PMF R)
    (T : R → AdaptiveAlgorithm V) :
    noisyRandomizedExpectedTests 𝒟 0 ρ T = (⟨ρ, T⟩ : RandomizedAlgorithm V R).expectedCost 𝒟 := by
  rw [noisyRandomizedExpectedTests_def, RandomizedGroupTest.expectedCost_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (ρ r).toReal * noisyTreeExpectedCost 𝒟 0 (T r) = _
  rw [noisyTreeExpectedCost_zero]

/-- At zero noise `δ = 0`, `noisyRandomizedErrorProb` equals the noiseless randomized
error probability. -/
lemma noisyRandomizedErrorProb_zero (𝒟 : HypergraphPrior V) (ρ : PMF R)
    (T : R → AdaptiveAlgorithm V) :
    noisyRandomizedErrorProb 𝒟 0 ρ T = (⟨ρ, T⟩ : RandomizedAlgorithm V R).errorProb 𝒟 := by
  rw [noisyRandomizedErrorProb_def, RandomizedGroupTest.errorProb_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (ρ r).toReal * noisyTreeErrorProb 𝒟 0 (T r) = _
  rw [noisyTreeErrorProb_def, noisyTreeSuccessProb_zero]
  have h1 := hypergraphSuccessProb_add_errorProb 𝒟 (T r)
  have hsub : 1 - hypergraphSuccessProb 𝒟 (T r) = hypergraphErrorProb 𝒟 (T r) := by linarith
  rw [hsub]

end RandomizedNoisy

/-! ### Finite-Sample Noisy SNAGT Repetition Wrapper -/

section NoisySNAGTWrapper

variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]

/-- Finite-sample Noisy SNAGT repetition wrapper: repeating every test of a randomized SNAGT
scheme `(ρ, S)` with uniform horizon bound `H` an odd number `ℓ` of times and taking majority
votes increases error probability by at most `H · majErrorProb δ ℓ` and multiplies expected test
count by `ℓ` up to an additive `ℓ · H² · majErrorProb δ ℓ` penalty. -/
theorem theorem_noisy_snagt_wrapper (𝒟 : HypergraphPrior V) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {ℓ : ℕ} (hodd : Odd ℓ)
    (ρ : PMF R) (S : R → SNAGTAlgorithm V) (H : ℕ) (hH : ∀ r, (S r).horizon ≤ H) :
    let S' : R → SNAGTAlgorithm V := fun r ↦ repeatSNAGT ℓ (S r)
    let alg : RandomizedAlgorithm V R := ⟨ρ, fun r ↦ (S r).toDTree⟩
    noisyRandomizedErrorProb 𝒟 δ ρ (fun r ↦ (S' r).toDTree) ≤
      alg.errorProb 𝒟 + (H : ℝ) * majErrorProb δ ℓ ∧
    noisyRandomizedExpectedTests 𝒟 δ ρ (fun r ↦ (S' r).toDTree) ≤
      (ℓ : ℝ) * alg.expectedCost 𝒟 + (ℓ : ℝ) * (H : ℝ) ^ 2 * majErrorProb δ ℓ := by
  intro S' alg
  have hmaj_nn : 0 ≤ majErrorProb δ ℓ := majErrorProb_nonneg hδ0 (by linarith) ℓ
  constructor
  · rw [noisyRandomizedErrorProb_def, RandomizedGroupTest.errorProb_def]
    calc
      ∑ r : R, (ρ r).toReal * noisyAdaptiveErrorProb 𝒟 δ (S' r).toDTree
          ≤ ∑ r : R, (ρ r).toReal * ((S r).errorProb 𝒟 + (H : ℝ) * majErrorProb δ ℓ) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hstep := noisyAdaptiveErrorProb_repeatSNAGT_le 𝒟 hδ0 hδ1 hodd (S r)
            have hHr : ((S r).horizon : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hH r)
            nlinarith
      _ = (∑ r : R, (ρ r).toReal * (S r).errorProb 𝒟) +
            (∑ r : R, (ρ r).toReal) * ((H : ℝ) * majErrorProb δ ℓ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ r : R, (ρ r).toReal * hypergraphErrorProb 𝒟 (S r).toDTree) +
            (H : ℝ) * majErrorProb δ ℓ := by
            rw [ρ.sum_toReal_eq_one, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [SemiNonAdaptiveGroupTest.errorProb_def]
  · rw [noisyRandomizedExpectedTests_def, RandomizedGroupTest.expectedCost_def]
    calc
      ∑ r : R, (ρ r).toReal * noisyAdaptiveExpectedTests 𝒟 δ (S' r).toDTree
          ≤ ∑ r : R, (ρ r).toReal *
              ((ℓ : ℝ) * (S r).expectedCost 𝒟 + (ℓ : ℝ) * (H : ℝ) ^ 2 * majErrorProb δ ℓ) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hstep := noisyAdaptiveExpectedTests_repeatSNAGT_le 𝒟 hδ0 hδ1 hodd (S r)
            have hHr : ((S r).horizon : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hH r)
            have hsq : ((S r).horizon : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hHr 2
            have hℓp : 0 ≤ (ℓ : ℝ) * majErrorProb δ ℓ := mul_nonneg (Nat.cast_nonneg _) hmaj_nn
            nlinarith
      _ = (ℓ : ℝ) * (∑ r : R, (ρ r).toReal * (S r).expectedCost 𝒟) +
            (∑ r : R, (ρ r).toReal) * ((ℓ : ℝ) * (H : ℝ) ^ 2 * majErrorProb δ ℓ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (ℓ : ℝ) * (∑ r : R, (ρ r).toReal * hypergraphExpectedCost 𝒟 (S r).toDTree) +
            (ℓ : ℝ) * (H : ℝ) ^ 2 * majErrorProb δ ℓ := by
            rw [ρ.sum_toReal_eq_one, one_mul]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [SemiNonAdaptiveGroupTest.expectedCost_def]

end NoisySNAGTWrapper

/-! ### Asymptotic Theorem 8.2 (Noisy SNAGT) -/

section AsymptoticNoisySNAGT

private lemma four_le_log_64 : (4 : ℝ) ≤ Real.log 64 := by
  have h1 : Real.exp 1 < (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp 4 < (64 : ℝ) := by
    have hexp : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp]
    have hpow : (Real.exp 1) ^ 4 < (2.8 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.8 : ℝ) ^ 4 < 64 := by norm_num
    linarith
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h4.le

private lemma noisy_snagt_rep_count_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {u n H : ℕ} (hu : 1 ≤ u) (hn : 64 ≤ n) (hH : H ≤ 4 * (u + 1) * n) :
    let x : ℝ := ((max H 1 : ℕ) : ℝ) ^ 2 * (n : ℝ)
    ((2 * Nat.ceil (Real.log x / (1 - 2 * δ) ^ 2) + 1 : ℕ) : ℝ) ≤
      10 * (Real.log ((u : ℝ) * (n : ℝ)) / (1 - 2 * δ) ^ 2) := by
  intro x
  set γ : ℝ := (1 - 2 * δ) ^ 2
  have hγ_pos : 0 < γ := sq_pos_of_pos (by linarith)
  have hγ_le1 : γ ≤ 1 := by
    have h1 : 0 ≤ 1 - 2 * δ := by linarith
    have h2 : 1 - 2 * δ ≤ 1 := by linarith
    nlinarith
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hn_ge64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hun_ge64 : (64 : ℝ) ≤ (u : ℝ) * (n : ℝ) := by nlinarith
  have hlog_ge4 : (4 : ℝ) ≤ Real.log ((u : ℝ) * (n : ℝ)) :=
    four_le_log_64.trans (Real.log_le_log (by norm_num) hun_ge64)
  have hmax_ge1 : (1 : ℝ) ≤ ((max H 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right H 1
  have hmax_le : ((max H 1 : ℕ) : ℝ) ≤ 8 * (u : ℝ) * (n : ℝ) := by
    have hH_le : H ≤ 8 * u * n := by
      have h1 : 4 * (u + 1) ≤ 8 * u := by omega
      exact hH.trans (Nat.mul_le_mul_right n h1)
    have h1_le : 1 ≤ 8 * u * n := by
      have : 1 * 1 ≤ (8 * u) * n := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hnat : max H 1 ≤ 8 * u * n := max_le hH_le h1_le
    exact_mod_cast hnat
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have hsq : (1 : ℝ) ≤ ((max H 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    change (1 : ℝ) ≤ ((max H 1 : ℕ) : ℝ) ^ 2 * (n : ℝ)
    nlinarith
  have hx_le : x ≤ ((u : ℝ) * (n : ℝ)) ^ 4 := by
    have hsq : ((max H 1 : ℕ) : ℝ) ^ 2 ≤ (8 * (u : ℝ) * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hmax_le 2
    have h1 : x ≤ 64 * (u : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
      change ((max H 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ≤ _
      have hmul := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ (n : ℝ))
      linarith [show (8 * (u : ℝ) * (n : ℝ)) ^ 2 * (n : ℝ) = 64 * (u : ℝ) ^ 2 * (n : ℝ) ^ 3 by
        ring]
    have h2 : 64 * (u : ℝ) ^ 2 * (n : ℝ) ^ 3 ≤ ((u : ℝ) * (n : ℝ)) ^ 4 := by
      have h64 : (64 : ℝ) ≤ (u : ℝ) ^ 2 * (n : ℝ) := by nlinarith
      have hfac : 0 ≤ (u : ℝ) ^ 2 * (n : ℝ) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h64 hfac
      linarith [show (u : ℝ) ^ 2 * (n : ℝ) * ((u : ℝ) ^ 2 * (n : ℝ) ^ 3) =
        ((u : ℝ) * (n : ℝ)) ^ 4 by ring]
    exact h1.trans h2
  have hlog_x_le : Real.log x ≤ 4 * Real.log ((u : ℝ) * (n : ℝ)) := by
    calc
      Real.log x ≤ Real.log (((u : ℝ) * (n : ℝ)) ^ 4) := Real.log_le_log (by linarith) hx_le
      _ = 4 * Real.log ((u : ℝ) * (n : ℝ)) := by rw [Real.log_pow]; norm_num
  have hlog_x_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hceil_lt : (Nat.ceil (Real.log x / γ) : ℝ) < Real.log x / γ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog_x_nn hγ_pos.le)
  have hdiv_le : Real.log x / γ ≤ 4 * (Real.log ((u : ℝ) * (n : ℝ)) / γ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog_x_le hγ_pos.le
  have h3_le : (3 : ℝ) ≤ 2 * (Real.log ((u : ℝ) * (n : ℝ)) / γ) := by
    have hge : Real.log ((u : ℝ) * (n : ℝ)) ≤ Real.log ((u : ℝ) * (n : ℝ)) / γ :=
      le_div_iff₀ hγ_pos |>.mpr (by nlinarith)
    linarith
  push_cast
  linarith

/-- **Theorem 8.2 (Noisy SNAGT)** (`main.tex:1340-1342`): for any hypergraph sequence `𝒟 m` with
`n_m → ∞`, `u_m ≥ 1` eventually, and `Pr_{e ~ 𝒟 m}(|e| > u_m) = o(1 / n_m)`, there exists a
universal constant `C > 0` independent of the symmetric binary test flip noise sequence
`δ : ℕ → ℝ` (`0 ≤ δ m < 1 / 2`) such that repeating each test of the NATAS SNAGT scheme
`O(log(u_m n_m) / (1 - 2δ_m)²)` times with majority voting yields a randomized SNAGT algorithm
with vanishing error probability and expected test count
`C * (log(u_m n_m) / (1 - 2δ_m)²) * (u_m H(X_m) + u_m log n_m)`. -/
theorem theorem_noisy_snagt {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (𝒟 : ∀ m, HypergraphPrior (V m)) (u : ℕ → ℕ)
    (hn : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ)) Filter.atTop Filter.atTop)
    (hu : ∀ᶠ m in Filter.atTop, 1 ≤ u m)
    (htail : Filter.Tendsto
      (fun m ↦ (Fintype.card (V m) : ℝ) *
        ∑ e : Finset (V m), if u m < e.card then (𝒟 m e).toReal else 0)
      Filter.atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℕ → ℝ), (∀ m, 0 ≤ δ m ∧ δ m < 1 / 2) →
        ∃ (H : ℕ → ℕ) (ρ : ∀ m, PMF (Fin (H m) → Finset (V m)))
          (S : ∀ m, (Fin (H m) → Finset (V m)) → SNAGTAlgorithm (V m)),
          Filter.Tendsto
            (fun m ↦ noisyRandomizedErrorProb (𝒟 m) (δ m) (ρ m) (fun r ↦ (S m r).toDTree))
            Filter.atTop (𝓝 0) ∧
          (∀ᶠ m in Filter.atTop,
            noisyRandomizedExpectedTests (𝒟 m) (δ m) (ρ m) (fun r ↦ (S m r).toDTree) ≤
              C * (Real.log ((u m : ℝ) * (Fintype.card (V m) : ℝ)) / (1 - 2 * δ m) ^ 2) *
                ((u m : ℝ) * priorEntropy (𝒟 m) +
                  (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ))) := by
  let u' : ℕ → ℕ := fun m ↦ max (u m) 1
  have htail' : Filter.Tendsto
      (fun m ↦ (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (u' m + 1))
      Filter.atTop (𝓝 0) := by
    refine htail.congr' ?_
    filter_upwards [hu] with m hum
    have hu_eq : u' m = u m := max_eq_left hum
    rw [largeEdgeTailProb_def, hu_eq]
    rfl
  obtain ⟨H, ρ, S₀, C₀, hC₀, hhor, hH, herr₀, hcost₀⟩ :=
    theorem_NATAS 𝒟 (fun m ↦ u' m + 1) hn (fun m ↦ by dsimp only [u']; omega) htail'
  refine ⟨10 * (2 * C₀ + 1), by positivity, fun δ hδ ↦ ?_⟩
  have hδ0 : ∀ m, 0 ≤ δ m := fun m ↦ (hδ m).1
  have hδ1 : ∀ m, δ m < 1 / 2 := fun m ↦ (hδ m).2
  let x : ℕ → ℝ := fun m ↦ ((max (H m) 1 : ℕ) : ℝ) ^ 2 * (Fintype.card (V m) : ℝ)
  let ℓ : ℕ → ℕ := fun m ↦ 2 * Nat.ceil (Real.log (x m) / (1 - 2 * δ m) ^ 2) + 1
  let S : ∀ m, (Fin (H m) → Finset (V m)) → SNAGTAlgorithm (V m) :=
    fun m r ↦ repeatSNAGT (ℓ m) (S₀ m r)
  have hodd : ∀ m, Odd (ℓ m) := fun m ↦ ⟨Nat.ceil (Real.log (x m) / (1 - 2 * δ m) ^ 2), rfl⟩
  have hwrap : ∀ m,
      noisyRandomizedErrorProb (𝒟 m) (δ m) (ρ m) (fun r ↦ (S m r).toDTree) ≤
        (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).errorProb (𝒟 m) +
          (H m : ℝ) * majErrorProb (δ m) (ℓ m) ∧
      noisyRandomizedExpectedTests (𝒟 m) (δ m) (ρ m) (fun r ↦ (S m r).toDTree) ≤
        (ℓ m : ℝ) * (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).expectedCost (𝒟 m) +
          (ℓ m : ℝ) * (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) := fun m ↦
    theorem_noisy_snagt_wrapper (𝒟 m) (hδ0 m) (hδ1 m) (hodd m) (ρ m) (S₀ m) (H m)
      (fun r ↦ (hhor m r).le)
  have hmaj_inv : ∀ m, 1 ≤ Fintype.card (V m) →
      (H m : ℝ) * majErrorProb (δ m) (ℓ m) ≤ 1 / (Fintype.card (V m) : ℝ) ∧
      (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) ≤ 1 / (Fintype.card (V m) : ℝ) := by
    intro m hn1
    have hn_pos : (0 : ℝ) < (Fintype.card (V m) : ℝ) := by exact_mod_cast (by omega : 0 < _)
    have hm_ge1 : (1 : ℝ) ≤ ((max (H m) 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_right (H m) 1
    have hm_pos : (0 : ℝ) < ((max (H m) 1 : ℕ) : ℝ) := by linarith
    have hHm_le : (H m : ℝ) ≤ ((max (H m) 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_left (H m) 1
    have hx_pos : 0 < x m := by
      change 0 < ((max (H m) 1 : ℕ) : ℝ) ^ 2 * (Fintype.card (V m) : ℝ)
      positivity
    have hmaj : majErrorProb (δ m) (ℓ m) ≤ 1 / x m :=
      majErrorProb_ceil_le (hδ0 m) (hδ1 m) hx_pos
    have hmaj_nn : 0 ≤ majErrorProb (δ m) (ℓ m) :=
      majErrorProb_nonneg (hδ0 m) (by linarith [hδ1 m]) (ℓ m)
    have hsq_le : (H m : ℝ) ^ 2 ≤ ((max (H m) 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hHm_le 2
    have h2 : (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) ≤ 1 / (Fintype.card (V m) : ℝ) := by
      calc
        (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m)
            ≤ ((max (H m) 1 : ℕ) : ℝ) ^ 2 * (1 / x m) :=
              mul_le_mul hsq_le hmaj hmaj_nn (by positivity)
        _ = 1 / (Fintype.card (V m) : ℝ) := by
              change ((max (H m) 1 : ℕ) : ℝ) ^ 2 *
                (1 / (((max (H m) 1 : ℕ) : ℝ) ^ 2 * (Fintype.card (V m) : ℝ))) = _
              field_simp [hm_pos.ne', hn_pos.ne']
    have h1 : (H m : ℝ) * majErrorProb (δ m) (ℓ m) ≤ 1 / (Fintype.card (V m) : ℝ) := by
      calc
        (H m : ℝ) * majErrorProb (δ m) (ℓ m)
            ≤ ((max (H m) 1 : ℕ) : ℝ) * (1 / x m) :=
              mul_le_mul hHm_le hmaj hmaj_nn hm_pos.le
        _ = 1 / (((max (H m) 1 : ℕ) : ℝ) * (Fintype.card (V m) : ℝ)) := by
              change ((max (H m) 1 : ℕ) : ℝ) *
                (1 / (((max (H m) 1 : ℕ) : ℝ) ^ 2 * (Fintype.card (V m) : ℝ))) = _
              field_simp [hm_pos.ne', hn_pos.ne']
        _ ≤ 1 / (Fintype.card (V m) : ℝ) :=
              one_div_le_one_div_of_le hn_pos (by nlinarith)
    exact ⟨h1, h2⟩
  refine ⟨H, ρ, S, ?_, ?_⟩
  · have hev1 : ∀ᶠ m in Filter.atTop, 1 ≤ Fintype.card (V m) := by
      filter_upwards [hn.eventually_ge_atTop (1 : ℝ)] with m hm
      exact_mod_cast hm
    have herr_le : ∀ᶠ m in Filter.atTop,
        noisyRandomizedErrorProb (𝒟 m) (δ m) (ρ m) (fun r ↦ (S m r).toDTree) ≤
          (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
            RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).errorProb (𝒟 m) +
            1 / (Fintype.card (V m) : ℝ) := by
      filter_upwards [hev1] with m hn1
      linarith [(hwrap m).1, (hmaj_inv m hn1).1]
    have hlim : Filter.Tendsto
        (fun m ↦ (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
            RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).errorProb (𝒟 m) +
          1 / (Fintype.card (V m) : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using herr₀.add (tendsto_const_nhds.div_atTop hn)
    exact squeeze_zero'
      (Filter.Eventually.of_forall fun m ↦
        noisyRandomizedErrorProb_nonneg (𝒟 m) (hδ0 m) (by linarith [hδ1 m]) (ρ m) _)
      herr_le hlim
  · have hev64 : ∀ᶠ m in Filter.atTop, 64 ≤ Fintype.card (V m) := by
      filter_upwards [hn.eventually_ge_atTop (64 : ℝ)] with m hm
      exact_mod_cast hm
    filter_upwards [hev64, hcost₀, hu] with m hn64 hcm hum
    have hu_eq : u' m = u m := max_eq_left hum
    rw [hu_eq] at hcm
    have hHm : H m ≤ 4 * (u m + 1) * Fintype.card (V m) := by
      have := hH m
      rwa [hu_eq] at this
    have hn1 : 1 ≤ Fintype.card (V m) := by omega
    have hn_ge64 : (64 : ℝ) ≤ (Fintype.card (V m) : ℝ) := by exact_mod_cast hn64
    have hu_ge1 : (1 : ℝ) ≤ (u m : ℝ) := by exact_mod_cast hum
    have hlog_n_ge4 : (4 : ℝ) ≤ Real.log (Fintype.card (V m) : ℝ) :=
      four_le_log_64.trans (Real.log_le_log (by norm_num) hn_ge64)
    have hent_nn : 0 ≤ priorEntropy (𝒟 m) := InformationTheory.pmfEntropyBase_nonneg 2 (𝒟 m)
    have hinv_le1 : 1 / (Fintype.card (V m) : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hpen_le1 : (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) ≤ 1 :=
      (hmaj_inv m hn1).2.trans hinv_le1
    have hu_succ : ((u m + 1 : ℕ) : ℝ) ≤ 2 * (u m : ℝ) := by push_cast; linarith
    have hcost_scaled :
        (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).expectedCost (𝒟 m) ≤
        2 * C₀ * ((u m : ℝ) * priorEntropy (𝒟 m) +
          (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ)) := by
      have hstep : ((u m + 1 : ℕ) : ℝ) * priorEntropy (𝒟 m) +
          ((u m + 1 : ℕ) : ℝ) * Real.log (Fintype.card (V m) : ℝ) ≤
          2 * ((u m : ℝ) * priorEntropy (𝒟 m) +
            (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ)) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hstep hC₀.le
      linarith
    have hone_le_rhs : (1 : ℝ) ≤
        (u m : ℝ) * priorEntropy (𝒟 m) + (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ) := by
      nlinarith
    have hinner :
        (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).expectedCost (𝒟 m) +
        (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) ≤
        (2 * C₀ + 1) * ((u m : ℝ) * priorEntropy (𝒟 m) +
          (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ)) := by nlinarith
    have hℓ_le : (ℓ m : ℝ) ≤
        10 * (Real.log ((u m : ℝ) * (Fintype.card (V m) : ℝ)) / (1 - 2 * δ m) ^ 2) :=
      noisy_snagt_rep_count_le (hδ0 m) (hδ1 m) hum hn64 hHm
    have hinner_nn : 0 ≤
        (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).expectedCost (𝒟 m) +
        (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) :=
      add_nonneg (RandomizedGroupTest.expectedCost_nonneg _ _)
        (mul_nonneg (sq_nonneg _) (majErrorProb_nonneg (hδ0 m) (by linarith [hδ1 m]) (ℓ m)))
    have hprod := mul_le_mul hℓ_le hinner hinner_nn (by
      have hun_ge64 : (64 : ℝ) ≤ (u m : ℝ) * (Fintype.card (V m) : ℝ) := by nlinarith
      have hlog_un_nn : 0 ≤ Real.log ((u m : ℝ) * (Fintype.card (V m) : ℝ)) :=
        Real.log_nonneg (by linarith)
      have hγ_pos : 0 < (1 - 2 * δ m) ^ 2 := sq_pos_of_pos (by linarith [hδ1 m])
      positivity)
    have hw := (hwrap m).2
    have hfac : (ℓ m : ℝ) * (⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).expectedCost (𝒟 m) +
        (ℓ m : ℝ) * (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m) =
        (ℓ m : ℝ) * ((⟨ρ m, fun r ↦ (S₀ m r).toDTree⟩ :
          RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))).expectedCost (𝒟 m) +
          (H m : ℝ) ^ 2 * majErrorProb (δ m) (ℓ m)) := by ring
    linarith [hw, hfac, hprod]

end AsymptoticNoisySNAGT

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for Section 8 (Part B): instantiates
`theorem_noisy_snagt_wrapper` on `fig1Prior` (`Fin 5`) with flip probability `δ = 1 / 10`,
odd repetition count `ℓ = 5`, and `natasRandomizedSNAGT fig1Prior 4 4 8 2 (by decide)`. -/
theorem part2_sec8b_nonvacuity_witness :
    let δ : ℝ := 1 / 10
    let ℓ : ℕ := 5
    let alg := natasRandomizedSNAGT fig1Prior 4 4 8 2 (by decide)
    let S : (Fin 8 → Finset (Fin 5)) → SNAGTAlgorithm (Fin 5) :=
      fun r ↦ snagtBucketAlgo fig1Prior 4 4 8 2 (extendTestSeq r)
    0 ≤ δ ∧ δ < 1 / 2 ∧ Odd ℓ ∧
    noisyRandomizedErrorProb fig1Prior δ alg.dist (fun r ↦ (repeatSNAGT ℓ (S r)).toDTree) ≤
      alg.errorProb fig1Prior + (8 : ℝ) * majErrorProb δ ℓ ∧
    noisyRandomizedExpectedTests fig1Prior δ alg.dist (fun r ↦ (repeatSNAGT ℓ (S r)).toDTree) ≤
      (ℓ : ℝ) * alg.expectedCost fig1Prior + (ℓ : ℝ) * (8 : ℝ) ^ 2 * majErrorProb δ ℓ := by
  intro δ ℓ alg S
  have hδ0 : (0 : ℝ) ≤ δ := by norm_num [δ]
  have hδ1 : δ < 1 / 2 := by norm_num [δ]
  have hodd : Odd ℓ := ⟨2, by norm_num [ℓ]⟩
  have hwrap := theorem_noisy_snagt_wrapper fig1Prior hδ0 hδ1 hodd alg.dist S 8
    (fun r ↦ (snagtBucketAlgo_horizon fig1Prior 4 4 8 2 (extendTestSeq r)).le)
  have halg_eq : (⟨alg.dist, fun r ↦ (S r).toDTree⟩ :
      RandomizedAlgorithm (Fin 5) (Fin 8 → Finset (Fin 5))) = alg := by
    change (⟨(natasRandomizedSNAGT fig1Prior 4 4 8 2 (by decide)).dist,
      fun r ↦ (S r).toDTree⟩ : RandomizedAlgorithm (Fin 5) (Fin 8 → Finset (Fin 5))) =
      natasRandomizedSNAGT fig1Prior 4 4 8 2 (by decide)
    rw [natasRandomizedSNAGT_def]
  rw [halg_eq] at hwrap
  exact ⟨hδ0, hδ1, hodd, hwrap.1, hwrap.2⟩

end Papers.arxiv_2412_17751
