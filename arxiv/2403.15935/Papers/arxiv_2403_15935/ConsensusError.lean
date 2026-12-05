module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fnu Hairi, Zifan Zhang, Jia Liu, "Sample
   and Communication Efficient Fully Decentralized MARL Policy Evaluation via a New Approach:
   Local TD update", arXiv:2403.15935, https://arxiv.org/abs/2403.15935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15935.MarkovChainMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Consensus Error Analysis and Average-Dynamics Reduction (`arXiv:2403.15935`)

This module proves the consensus-error contraction and average-parameter decoupling results for
Algorithm 1 (`alg: local_average`) in `arXiv:2403.15935` (Section 5.1, Appendix C):

1. **Static Nedić–Ozdaglar Proposition 1** (`abs_pow_sub_inv_card_le`,
   `matL2Norm_pow_sub_uniformMat_le`): for any doubly stochastic consensus weight matrix `A`
   satisfying Assumption 3 (`IsConsensusWeightMatrix`) on `N ≥ 2` agents, without assuming
   symmetry of `A`, every power `A^k` satisfies `|(A^k)_{ij} - 1/N| ≤ 2 (1 - η^{N-1})^k` and
   `‖(Aᵀ)^k - \frac{1}{N}\mathbf{1}\mathbf{1}^\top‖_2 ≤ 2 N (1 - η^{N-1})^k`.
2. **Average-dynamics reduction** (`localTDAvg_eq_singleAgent`): because `A` is doubly stochastic,
   the agent-averaged iterates `(\bar{w}_{l,k}, \bar{\mu}_{l,k})` of Algorithm 1 coincide
   identically with single-agent TD(0) (`singleAgentTD (avgReward mdp)`) at time `l K + k`.
3. **Uniform tracker bound** (`localTDMu_abs_le`): under `HasBoundedRewards`, `0 ≤ β ≤ 1`, and
   `∀ i, |μ₀ i| ≤ rMax`, every local reward tracker satisfies `|μ^i_{l,k}| ≤ rMax`.
4. **Lemma 1 (`lem: con_err`, `consensusError_norm_bound`)**: explicit contraction bound
   `‖Q_{L,0}‖_2 ≤ κ₁ ρ^L ‖Q_{0,0}‖_2 + κ₂ β K / (1 - ρ)` with `0 < ρ < 1` under the sharp strict
   step-size condition `β K < min (1/2) (η^{N-1} / (4 (1 - η^{N-1})))` and `∀ i, |μ₀ i| ≤ rMax`.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2403_15935

/-! ### Static Consensus Convergence (Nedić–Ozdaglar Proposition 1) -/

section ConsensusConvergence

variable {N : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- The uniform averaging matrix `J_N = \frac{1}{N} \mathbf{1}\mathbf{1}^\top`. -/
def uniformMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ (N : ℝ)⁻¹

/-- Entry evaluation of `uniformMat`. -/
theorem uniformMat_apply (N : ℕ) (i j : Fin N) :
    uniformMat N i j = (N : ℝ)⁻¹ := by
  rfl

/-- Right-multiplying `uniformMat N` by a doubly stochastic matrix leaves it unchanged. -/
theorem uniformMat_mul_of_mem_doublyStochastic {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin N)) :
    uniformMat N * A = uniformMat N := by
  ext i j
  simp only [Matrix.mul_apply, uniformMat_apply, ← Finset.mul_sum,
    sum_col_of_mem_doublyStochastic hA j, mul_one]

/-- Left-multiplying `uniformMat N` by a doubly stochastic matrix leaves it unchanged. -/
theorem mul_uniformMat_of_mem_doublyStochastic {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin N)) :
    A * uniformMat N = uniformMat N := by
  ext i j
  simp only [Matrix.mul_apply, uniformMat_apply, ← Finset.sum_mul,
    sum_row_of_mem_doublyStochastic hA i, one_mul]

/-- The transpose of a consensus weight matrix also satisfies `IsConsensusWeightMatrix`. -/
theorem isConsensusWeightMatrix_transpose (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hA : IsConsensusWeightMatrix mdp A η) :
    IsConsensusWeightMatrix mdp Aᵀ η := by
  obtain ⟨hη, hconn, hds, hdiag, hoff⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  rw [isConsensusWeightMatrix_iff]
  refine ⟨hη, hconn, transpose_mem_doublyStochastic_iff.mpr hds, fun i ↦ hdiag i,
    fun i j hij ↦ ?_⟩
  obtain ⟨hadj, hnot⟩ := hoff j i hij.symm
  exact ⟨fun h ↦ hadj h.symm, fun h ↦ hnot (fun h' ↦ h h'.symm)⟩

/-- On a connected network with `N ≥ 2` agents, any consensus weight threshold satisfies
`\eta \le 1/2`. -/
theorem eta_le_half_of_consensus (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hN : 2 ≤ N)
    (hA : IsConsensusWeightMatrix mdp A η) : η ≤ 1 / 2 := by
  obtain ⟨-, hconn, hds, hdiag, hoff⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hreach : mdp.network.Reachable i₀ i₁ := hconn i₀ i₁
  obtain ⟨w⟩ := hreach
  generalize hv : i₁ = v at w hne
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ j _ hadj _ =>
    have hij : i₀ ≠ j := hadj.ne
    have h1 : η ≤ A i₀ i₀ := hdiag i₀
    have h2 : η ≤ A i₀ j := (hoff i₀ j hij).1 hadj
    have hsum : ∑ u : Fin N, A i₀ u = 1 := sum_row_of_mem_doublyStochastic hds i₀
    have hpair : A i₀ i₀ + A i₀ j ≤ ∑ u : Fin N, A i₀ u := by
      have hsub : ({i₀, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u ↦ A i₀ u) hsub
        fun u _ _ ↦ nonneg_of_mem_doublyStochastic hds
      rwa [Finset.sum_pair hij] at hle
    linarith

private theorem pow_walk_length_ge_eta_pow (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hA : IsConsensusWeightMatrix mdp A η)
    {u v : Fin N} (w : mdp.network.Walk u v) :
    η ^ w.length ≤ (A ^ w.length) u v := by
  obtain ⟨hη, -, hds, -, hoff⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rename_i x y z
    rw [SimpleGraph.Walk.length_cons, pow_succ', pow_succ', Matrix.mul_apply]
    have hxy : η ≤ A x y := (hoff x y hadj.ne).1 hadj
    have hpow_ds : A ^ p.length ∈ doublyStochastic ℝ (Fin N) := pow_mem hds p.length
    have hnn : ∀ q : Fin N, 0 ≤ A x q * (A ^ p.length) q z := fun q ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hds)
        (nonneg_of_mem_doublyStochastic hpow_ds)
    calc η * η ^ p.length
        ≤ A x y * (A ^ p.length) y z :=
          mul_le_mul hxy ih (pow_nonneg hη.le _) (nonneg_of_mem_doublyStochastic hds)
      _ ≤ ∑ q : Fin N, A x q * (A ^ p.length) q z :=
          Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ y)

private theorem pow_add_ge_eta_pow_of_self_loop (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hA : IsConsensusWeightMatrix mdp A η)
    {u v : Fin N} {k : ℕ} (hk : η ^ k ≤ (A ^ k) u v) (r : ℕ) :
    η ^ (k + r) ≤ (A ^ (k + r)) u v := by
  obtain ⟨hη, -, hds, hdiag, -⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  induction r with
  | zero => simpa using hk
  | succ r ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ, Matrix.mul_apply]
    have hpow_ds : A ^ (k + r) ∈ doublyStochastic ℝ (Fin N) := pow_mem hds (k + r)
    have hnn : ∀ q : Fin N, 0 ≤ (A ^ (k + r)) u q * A q v := fun q ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hpow_ds)
        (nonneg_of_mem_doublyStochastic hds)
    calc η ^ (k + r) * η
        ≤ (A ^ (k + r)) u v * A v v :=
          mul_le_mul ih (hdiag v) hη.le (nonneg_of_mem_doublyStochastic hpow_ds)
      _ ≤ ∑ q : Fin N, (A ^ (k + r)) u q * A q v :=
          Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ v)

/-- Under Assumption 3, the `(N - 1)`-th power of `A` is entrywise bounded below by `\eta^{N-1}`. -/
theorem pow_sub_one_apply_ge_eta_pow (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hA : IsConsensusWeightMatrix mdp A η)
    (i j : Fin N) :
    η ^ (N - 1) ≤ (A ^ (N - 1)) i j := by
  obtain ⟨-, hconn, -, -, -⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  refine (hconn i j).elim_path fun p ↦ ?_
  have hlen_supp : p.1.support.length ≤ N := by
    have h := p.2.support_nodup.length_le_card
    simpa [Fintype.card_fin] using h
  have hlen_le : p.1.length ≤ N - 1 := by
    have hsupp : p.1.support.length = p.1.length + 1 := SimpleGraph.Walk.length_support p.1
    omega
  have hwalk := pow_walk_length_ge_eta_pow mdp A η hA p.1
  have hpad := pow_add_ge_eta_pow_of_self_loop mdp A η hA hwalk ((N - 1) - p.1.length)
  rwa [Nat.add_sub_of_le hlen_le] at hpad

private theorem nat_le_two_pow_pred (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hr : r + 1 ≤ 2 ^ r := ih (by omega)
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at hpow ⊢
      omega

private theorem half_le_one_sub_eta_pow_pow (N : ℕ) (η : ℝ) (hN : 2 ≤ N)
    (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ (1 - η ^ (N - 1)) ^ (N - 1) := by
  let m : ℕ := N - 1
  have hm : 1 ≤ m := by omega
  have hx_nn : 0 ≤ η ^ m := pow_nonneg hη_pos.le m
  have hx_le : η ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hη_pos.le hη_half m
  have hmx_le : (m : ℝ) * η ^ m ≤ 1 / 2 := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast nat_le_two_pow_pred m hm
    have hhalf : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm_eq, pow_succ]
    calc (m : ℝ) * η ^ m
        ≤ (2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul hm_le hx_le hx_nn (by positivity)
      _ = (2 : ℝ) ^ (m - 1) * ((1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ)) := by rw [hhalf]
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m - 1) * (1 / 2 : ℝ) := by
          rw [mul_pow]; ring
      _ = 1 / 2 := by norm_num
  have hneg : -2 ≤ -(η ^ m) := by
    have : η ^ m ≤ 1 := hx_le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  have hbern : 1 + (m : ℝ) * (-(η ^ m)) ≤ (1 + (-(η ^ m))) ^ m :=
    one_add_mul_le_pow hneg m
  have hbern' : 1 - (m : ℝ) * η ^ m ≤ (1 - η ^ m) ^ m := by
    simpa [sub_eq_add_neg, mul_neg] using hbern
  linarith

/-- Static consensus convergence (Nedić–Ozdaglar Proposition 1, without requiring symmetry of `A`):
for `N ≥ 2` and any consensus weight matrix `A` satisfying Assumption 3,
`|(A^k)_{ij} - 1/N| ≤ 2 (1 - η^{N-1})^k` for every `k : ℕ` and `i, j : Fin N`. -/
theorem abs_pow_sub_inv_card_le (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hN : 2 ≤ N)
    (hA : IsConsensusWeightMatrix mdp A η) (k : ℕ) (i j : Fin N) :
    |(A ^ k) i j - (N : ℝ)⁻¹| ≤ 2 * (1 - η ^ (N - 1)) ^ k := by
  obtain ⟨hη_pos, -, hds, -, -⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  have hη_half : η ≤ 1 / 2 := eta_le_half_of_consensus mdp A η hN hA
  have hrow : A ∈ rowStochastic ℝ (Fin N) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).1
  have hN_pos : (0 : ℝ) < N := by positivity
  let unifVec : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hunif_nn : ∀ u : Fin N, 0 ≤ unifVec u := fun _ ↦ inv_nonneg.mpr hN_pos.le
  have hunif_sum : ∑ u : Fin N, unifVec u = 1 := by
    simp [unifVec, Finset.sum_const, mul_inv_cancel₀ hN_pos.ne']
  have hunif_stat : unifVec ᵥ* A = unifVec := by
    ext u
    simp only [vecMul, dotProduct, unifVec, ← Finset.mul_sum,
      sum_col_of_mem_doublyStochastic hds u, mul_one]
  let π : PMF (Fin N) := pmfOfProbVec unifVec hunif_nn hunif_sum
  have hstat : (rowStochasticToMarkovChain A hrow).IsStationary π :=
    isStationary_pmfOfProbVec A hrow unifVec hunif_nn hunif_sum hunif_stat
  have hmin : ∀ u v : Fin N, η ^ (N - 1) ≤ (A ^ (N - 1)) u v :=
    pow_sub_one_apply_ge_eta_pow mdp A η hA
  have hdist := dist_pow_le_block_contraction A hrow π hstat hmin k i
  have habs := abs_sub_le_dist (((rowStochasticToMarkovChain A hrow) ^ k) i) π j
  rw [rowStochasticToMarkovChain_pow_toReal, pmfOfProbVec_apply_toReal] at habs
  have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
  rw [hcard] at hdist
  let m : ℕ := N - 1
  have hm_pos : 0 < m := by omega
  let x : ℝ := η ^ m
  have hx_pos : 0 < x := pow_pos hη_pos m
  have hx_le_half : x ≤ 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (pow_le_pow_left₀ hη_pos.le hη_half m).trans (by simpa using h1)
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have h1mx_le1 : 1 - x ≤ 1 := by linarith
  have hN_eq : (N : ℝ) = (m : ℝ) + 1 := by
    have : N = m + 1 := by omega
    exact_mod_cast this
  have hNx_le1 : (N : ℝ) * x ≤ 1 := by
    have h0 : Fin N := ⟨0, by omega⟩
    have hpow_ds : A ^ m ∈ doublyStochastic ℝ (Fin N) := pow_mem hds m
    have hsum1 : ∑ v : Fin N, (A ^ m) h0 v = 1 := sum_row_of_mem_doublyStochastic hpow_ds h0
    have hsum_le : ∑ _v : Fin N, x ≤ ∑ v : Fin N, (A ^ m) h0 v :=
      Finset.sum_le_sum fun v _ ↦ hmin h0 v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum1] at hsum_le
    exact hsum_le
  have h1mNx_nn : 0 ≤ 1 - (N : ℝ) * x := by linarith
  have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    have hneg : -2 ≤ -x := by linarith
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hneg m
  have hbase : 1 - (N : ℝ) * x ≤ (1 - x) ^ m := by
    have : (m : ℝ) * x ≤ (N : ℝ) * x := by nlinarith
    linarith
  have hpow_q : (1 - (N : ℝ) * x) ^ (k / m) ≤ (1 - x) ^ ((k / m) * m) := by
    calc (1 - (N : ℝ) * x) ^ (k / m)
        ≤ ((1 - x) ^ m) ^ (k / m) := pow_le_pow_left₀ h1mNx_nn hbase (k / m)
      _ = (1 - x) ^ (m * (k / m)) := (pow_mul (1 - x) m (k / m)).symm
      _ = (1 - x) ^ ((k / m) * m) := by rw [mul_comm]
  have hrem_le : k % m ≤ m := (Nat.mod_lt k hm_pos).le
  have hrem_lb : (1 : ℝ) / 2 ≤ (1 - x) ^ (k % m) := by
    calc (1 : ℝ) / 2
        ≤ (1 - x) ^ m := half_le_one_sub_eta_pow_pow N η hN hη_pos hη_half
      _ ≤ (1 - x) ^ (k % m) := pow_le_pow_of_le_one h1mx_nn h1mx_le1 hrem_le
  have hk_eq : (k / m) * m + k % m = k := by
    rw [mul_comm]
    exact Nat.div_add_mod k m
  have hfinal : (1 - (N : ℝ) * x) ^ (k / m) ≤ 2 * (1 - x) ^ k := by
    calc (1 - (N : ℝ) * x) ^ (k / m)
        ≤ (1 - x) ^ ((k / m) * m) := hpow_q
      _ = 1 * (1 - x) ^ ((k / m) * m) := (one_mul _).symm
      _ ≤ (2 * (1 - x) ^ (k % m)) * (1 - x) ^ ((k / m) * m) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1mx_nn _)
      _ = 2 * ((1 - x) ^ ((k / m) * m) * (1 - x) ^ (k % m)) := by ring
      _ = 2 * (1 - x) ^ ((k / m) * m + k % m) := by rw [← pow_add]
      _ = 2 * (1 - x) ^ k := by rw [hk_eq]
  exact habs.trans (hdist.trans hfinal)

/-- Induced `\ell_2` norm bound `\|(A^\top)^k - \frac{1}{N}\mathbf{1}\mathbf{1}^\top\|_2
\le 2 N (1 - \eta^{N-1})^k` for every `k : ℕ`. -/
theorem matL2Norm_pow_sub_uniformMat_le (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (hN : 2 ≤ N)
    (hA : IsConsensusWeightMatrix mdp A η) (k : ℕ) :
    matL2Norm (Aᵀ ^ k - uniformMat N) ≤ 2 * (N : ℝ) * (1 - η ^ (N - 1)) ^ k := by
  obtain ⟨hη_pos, -, -, -, -⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  have hη_half : η ≤ 1 / 2 := eta_le_half_of_consensus mdp A η hN hA
  have hAT : IsConsensusWeightMatrix mdp Aᵀ η := isConsensusWeightMatrix_transpose mdp A η hA
  have h1mx_nn : 0 ≤ 1 - η ^ (N - 1) := by
    have hpow : η ^ (N - 1) ≤ (1 / 2 : ℝ) ^ (N - 1) :=
      pow_le_pow_left₀ hη_pos.le hη_half (N - 1)
    have hle1 : (1 / 2 : ℝ) ^ (N - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  let B : ℝ := 2 * (1 - η ^ (N - 1)) ^ k
  have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (pow_nonneg h1mx_nn k)
  have hentry : ∀ i j : Fin N, ((Aᵀ ^ k - uniformMat N) i j) ^ 2 ≤ B ^ 2 := fun i j ↦ by
    have h := abs_pow_sub_inv_card_le mdp Aᵀ η hN hAT k i j
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [Matrix.sub_apply, uniformMat_apply, sq_abs] using hsq
  calc matL2Norm (Aᵀ ^ k - uniformMat N)
      ≤ Real.sqrt (∑ i : Fin N, ∑ j : Fin N, ((Aᵀ ^ k - uniformMat N) i j) ^ 2) :=
        matL2Norm_le_sqrt_sum_sq _
    _ ≤ Real.sqrt (∑ _i : Fin N, ∑ _j : Fin N, B ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j)
    _ = Real.sqrt (((N : ℝ) * B) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        congr 1
        ring
    _ = (N : ℝ) * B := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) hB_nn)
    _ = 2 * (N : ℝ) * (1 - η ^ (N - 1)) ^ k := by dsimp only [B]; ring

end ConsensusConvergence

/-! ### Average-Dynamics Reduction and Uniform Tracker Bound -/

section AverageDynamics

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- One local TD step for the agent-averaged reward tracker `\bar{\mu}_{l, k}`. -/
theorem localTDAvgMu_step_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) :
    localTDAvgMu mdp φ A β K ω w₀ μ₀ l (k + 1) =
      (1 - β) * localTDAvgMu mdp φ A β K ω w₀ μ₀ l k +
        β * avgReward mdp (ω (l * K + k)).1 (ω (l * K + k)).2 := by
  simp only [localTDAvgMu_eq, localTDMu_step_succ, avgReward_eq, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Continuity of `\bar{\mu}` across a consensus round. -/
theorem localTDAvgMu_succ_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) :
    localTDAvgMu mdp φ A β K ω w₀ μ₀ (l + 1) 0 =
      localTDAvgMu mdp φ A β K ω w₀ μ₀ l K := by
  simp only [localTDAvgMu_eq, localTDMu_succ_zero]

/-- One local TD step for the agent-averaged parameter `\bar{w}_{l, k}`. -/
theorem localTDAvgW_step_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) :
    localTDAvgW mdp φ A β K ω w₀ μ₀ l (k + 1) =
      (tdUpdateStep φ β (avgReward mdp (ω (l * K + k)).1 (ω (l * K + k)).2)
        (ω (l * K + k)).1 (ω (l * K + k + 1)).1
        (localTDAvgW mdp φ A β K ω w₀ μ₀ l k)
        (localTDAvgMu mdp φ A β K ω w₀ μ₀ l k)).1 := by
  let t := l * K + k
  let s := (ω t).1
  let a := (ω t).2
  let s' := (ω (t + 1)).1
  have h1 : localTDAvgW mdp φ A β K ω w₀ μ₀ l (k + 1) =
      (N : ℝ)⁻¹ • ((∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i) +
        (∑ i : Fin N, β * (mdp.reward i s a - localTDMu mdp φ A β K ω w₀ μ₀ l k i +
          ⟪φ s', localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ -
          ⟪φ s, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫)) • φ s) := by
    simp only [localTDAvgW_eq, localTDW_step_succ, tdUpdateStep_fst, Finset.sum_add_distrib,
      Finset.sum_smul]
    rfl
  rw [h1, smul_add, smul_smul, tdUpdateStep_fst, localTDAvgW_eq]
  congr 1
  congr 1
  have hinner1 : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪φ s', localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ =
      ⟪φ s', (N : ℝ)⁻¹ • ∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ := by
    rw [inner_smul_right, inner_sum]
  have hinner2 : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪φ s, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ =
      ⟪φ s, (N : ℝ)⁻¹ • ∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ := by
    rw [inner_smul_right, inner_sum]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [avgReward_eq, localTDAvgMu_eq]
  change (N : ℝ)⁻¹ * (β * (((∑ i : Fin N, mdp.reward i s a) -
      ∑ i : Fin N, localTDMu mdp φ A β K ω w₀ μ₀ l k i) +
      (∑ i : Fin N, ⟪φ s', localTDW mdp φ A β K ω w₀ μ₀ l k i⟫) -
      ∑ i : Fin N, ⟪φ s, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫)) =
    β * ((N : ℝ)⁻¹ * ∑ i : Fin N, mdp.reward i s a -
      (N : ℝ)⁻¹ * ∑ i : Fin N, localTDMu mdp φ A β K ω w₀ μ₀ l k i +
      ⟪φ s', (N : ℝ)⁻¹ • ∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ -
      ⟪φ s, (N : ℝ)⁻¹ • ∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫)
  rw [← hinner1, ← hinner2]
  ring

/-- Invariance of `\bar{w}` across a consensus step when `A` is doubly stochastic. -/
theorem localTDAvgW_succ_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (hds : A ∈ doublyStochastic ℝ (Fin N)) (l : ℕ) :
    localTDAvgW mdp φ A β K ω w₀ μ₀ (l + 1) 0 =
      localTDAvgW mdp φ A β K ω w₀ μ₀ l K := by
  simp only [localTDAvgW_eq, localTDW_succ_zero]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hds j, one_smul]

/-- Exact average-dynamics reduction (Section 5.1 / Appendix C): when `A` is doubly stochastic,
the agent-averaged iterates `(\bar{w}_{l,k}, \bar{\mu}_{l,k})` of Algorithm 1 equal the
single-agent TD(0) iterates (`Algorithm 2`) driven by `\bar{r}` at time `l K + k`. -/
theorem localTDAvg_eq_singleAgent (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (hds : A ∈ doublyStochastic ℝ (Fin N)) (l k : ℕ) :
    localTDAvgW mdp φ A β K ω w₀ μ₀ l k =
        singleAgentW (avgReward mdp) φ β ω
          ((N : ℝ)⁻¹ • ∑ i : Fin N, w₀ i) ((N : ℝ)⁻¹ * ∑ i : Fin N, μ₀ i) (l * K + k) ∧
      localTDAvgMu mdp φ A β K ω w₀ μ₀ l k =
        singleAgentMu (avgReward mdp) φ β ω
          ((N : ℝ)⁻¹ • ∑ i : Fin N, w₀ i) ((N : ℝ)⁻¹ * ∑ i : Fin N, μ₀ i) (l * K + k) := by
  let wBar0 : EuclideanSpace ℝ (Fin n) := (N : ℝ)⁻¹ • ∑ i : Fin N, w₀ i
  let μBar0 : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, μ₀ i
  have hinner : ∀ l',
      (localTDAvgW mdp φ A β K ω w₀ μ₀ l' 0 =
          singleAgentW (avgReward mdp) φ β ω wBar0 μBar0 (l' * K) ∧
        localTDAvgMu mdp φ A β K ω w₀ μ₀ l' 0 =
          singleAgentMu (avgReward mdp) φ β ω wBar0 μBar0 (l' * K)) →
      ∀ k',
        localTDAvgW mdp φ A β K ω w₀ μ₀ l' k' =
            singleAgentW (avgReward mdp) φ β ω wBar0 μBar0 (l' * K + k') ∧
          localTDAvgMu mdp φ A β K ω w₀ μ₀ l' k' =
            singleAgentMu (avgReward mdp) φ β ω wBar0 μBar0 (l' * K + k') := by
    intro l' hbase k'
    induction k' with
    | zero => simpa using hbase
    | succ k' ih =>
      obtain ⟨hw, hμ⟩ := ih
      constructor
      · rw [localTDAvgW_step_succ, tdUpdateStep_fst, hw, hμ, ← Nat.add_assoc, singleAgentW_succ]
      · rw [localTDAvgMu_step_succ, hμ, ← Nat.add_assoc, singleAgentMu_succ]
  have hround : ∀ l',
      localTDAvgW mdp φ A β K ω w₀ μ₀ l' 0 =
          singleAgentW (avgReward mdp) φ β ω wBar0 μBar0 (l' * K) ∧
        localTDAvgMu mdp φ A β K ω w₀ μ₀ l' 0 =
          singleAgentMu (avgReward mdp) φ β ω wBar0 μBar0 (l' * K) := by
    intro l'
    induction l' with
    | zero =>
      constructor
      · simp only [localTDAvgW_eq, localTDW_zero_zero, Nat.zero_mul, singleAgentW_zero, wBar0]
      · simp only [localTDAvgMu_eq, localTDMu_zero_zero, Nat.zero_mul, singleAgentMu_zero, μBar0]
    | succ l' ih =>
      have hK := hinner l' ih K
      rw [localTDAvgW_succ_zero mdp φ A β K ω w₀ μ₀ hds l', localTDAvgMu_succ_zero]
      have hmul : (l' + 1) * K = l' * K + K := Nat.succ_mul l' K
      rw [hmul]
      exact hK
  exact hinner l (hround l) k

/-- Uniform bound `|\mu^i_{l, k}| \le r_{\max}` for all rounds `l`, local steps `k`, and agents `i`
under Assumption 2 (`HasBoundedRewards`), `0 ≤ β ≤ 1`, and `∀ i, |μ₀ i| ≤ rMax`. -/
theorem localTDMu_abs_le (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (rMax : ℝ) (hr : HasBoundedRewards mdp rMax) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hμ₀ : ∀ i : Fin N, |μ₀ i| ≤ rMax) (l k : ℕ) (i : Fin N) :
    |localTDMu mdp φ A β K ω w₀ μ₀ l k i| ≤ rMax := by
  have hinner : ∀ l',
      (∀ i', |localTDMu mdp φ A β K ω w₀ μ₀ l' 0 i'| ≤ rMax) →
      ∀ k' i', |localTDMu mdp φ A β K ω w₀ μ₀ l' k' i'| ≤ rMax := by
    intro l' hbase k'
    induction k' with
    | zero => exact hbase
    | succ k' ih =>
      intro i'
      rw [localTDMu_step_succ]
      have hr_i :=
        ((hasBoundedRewards_iff mdp rMax).mp hr).2 i' (ω (l' * K + k')).1 (ω (l' * K + k')).2
      have h1mβ : 0 ≤ 1 - β := by linarith
      calc |(1 - β) * localTDMu mdp φ A β K ω w₀ μ₀ l' k' i' +
              β * mdp.reward i' (ω (l' * K + k')).1 (ω (l' * K + k')).2|
          ≤ |(1 - β) * localTDMu mdp φ A β K ω w₀ μ₀ l' k' i'| +
              |β * mdp.reward i' (ω (l' * K + k')).1 (ω (l' * K + k')).2| := abs_add_le _ _
        _ = (1 - β) * |localTDMu mdp φ A β K ω w₀ μ₀ l' k' i'| +
              β * |mdp.reward i' (ω (l' * K + k')).1 (ω (l' * K + k')).2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mβ, abs_of_nonneg hβ0]
        _ ≤ (1 - β) * rMax + β * rMax := by nlinarith [ih i', hr_i]
        _ = rMax := by ring
  have hround : ∀ l' i', |localTDMu mdp φ A β K ω w₀ μ₀ l' 0 i'| ≤ rMax := by
    intro l'
    induction l' with
    | zero =>
      intro i'
      rw [localTDMu_zero_zero]
      exact hμ₀ i'
    | succ l' ih =>
      intro i'
      rw [localTDMu_succ_zero]
      exact hinner l' ih K i'
  exact hinner l (hround l) k i

end AverageDynamics

/-! ### Consensus Error Recursion and Lemma 1 (`lem: con_err`) -/

section ConsensusErrorLemma

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- Outer product matrix `u v^\top \in \mathbb{R}^{m \times k}`. -/
private def outerMat {m k : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r c ↦ u r * v c

private theorem matL2Norm_outerMat_le {m k : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin k)) :
    matL2Norm (outerMat u v) ≤ ‖u‖ * ‖v‖ := by
  refine matL2Norm_le_of_mulVec (outerMat u v) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun x ↦ ?_
  have hvec : WithLp.toLp 2 (outerMat u v *ᵥ x.ofLp) = ⟪v, x⟫ • u := by
    ext r
    simp only [outerMat, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    have hinner : ⟪v, x⟫ = ∑ c : Fin k, x c * v c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    change ∑ c : Fin k, u r * v c * x.ofLp c = ⟪v, x⟫ * u r
    rw [hinner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hvec, norm_smul, Real.norm_eq_abs]
  calc |⟪v, x⟫| * ‖u‖
      ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

/-- One-step linear operator `B_{l,k} = I + \beta \phi(s_{l,k})
(\phi(s_{l,k+1}) - \phi(s_{l,k}))^\top` acting on the consensus error matrix
(Appendix C, Eq. 1964). -/
def tdStepMat (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (s s' : S) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + β • outerMat (φ s) (φ s' - φ s)

/-- Norm bound `\|B_{l,k}\|_2 \le 1 + 2 \beta` under `\|\phi(s)\|_2 \le 1` and `0 \le \beta`. -/
theorem matL2Norm_tdStepMat_le (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (s s' : S)
    (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (hβ : 0 ≤ β) :
    matL2Norm (tdStepMat φ β s s') ≤ 1 + 2 * β := by
  have hdiff : ‖φ s' - φ s‖ ≤ 2 := by
    calc ‖φ s' - φ s‖ ≤ ‖φ s'‖ + ‖φ s‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hφ s') (hφ s)
      _ = 2 := by norm_num
  calc matL2Norm (tdStepMat φ β s s')
      ≤ matL2Norm (1 : Matrix (Fin n) (Fin n) ℝ) +
          matL2Norm (β • outerMat (φ s) (φ s' - φ s)) := matL2Norm_add_le _ _
    _ ≤ 1 + |β| * matL2Norm (outerMat (φ s) (φ s' - φ s)) := by
        rw [matL2Norm_smul]
        exact add_le_add matL2Norm_one_le le_rfl
    _ = 1 + β * matL2Norm (outerMat (φ s) (φ s' - φ s)) := by rw [abs_of_nonneg hβ]
    _ ≤ 1 + β * (‖φ s‖ * ‖φ s' - φ s‖) := by
        gcongr
        exact matL2Norm_outerMat_le _ _
    _ ≤ 1 + β * (1 * 2) := by
        gcongr
        exact hφ s
    _ = 1 + 2 * β := by ring

/-- One-step inhomogeneous noise matrix
`C_{l,k} = \beta \phi(s_{l,k}) ((r^i(s_{l,k}, a_{l,k}) - \mu^i_{l,k})_{i=1}^N)^\top`
(Appendix C, Eq. 1971). -/
def tdNoiseMat (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (l k : ℕ) :
    Matrix (Fin n) (Fin N) ℝ :=
  let t := l * K + k
  let s := (ω t).1
  let a := (ω t).2
  β • outerMat (φ s)
    (WithLp.toLp 2 fun i : Fin N ↦ mdp.reward i s a - localTDMu mdp φ A β K ω w₀ μ₀ l k i)

/-- Norm bound `\|C_{l,k}\|_2 \le 2 \beta \sqrt{N} r_{\max}` (Appendix C, Eq. 1973). -/
theorem matL2Norm_tdNoiseMat_le (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (rMax : ℝ) (hr : HasBoundedRewards mdp rMax) (hφ : ∀ u : S, ‖φ u‖ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hμ₀ : ∀ i : Fin N, |μ₀ i| ≤ rMax) (l k : ℕ) :
    matL2Norm (tdNoiseMat mdp φ A β K ω w₀ μ₀ l k) ≤ 2 * β * Real.sqrt N * rMax := by
  let t := l * K + k
  let s := (ω t).1
  let a := (ω t).2
  let d : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ mdp.reward i s a - localTDMu mdp φ A β K ω w₀ μ₀ l k i
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have hd_entry : ∀ i : Fin N, ‖d i‖ ^ 2 ≤ (2 * rMax) ^ 2 := fun i ↦ by
    have hr_i := ((hasBoundedRewards_iff mdp rMax).mp hr).2 i s a
    have hμ_i := localTDMu_abs_le mdp φ A β K ω w₀ μ₀ rMax hr hβ0 hβ1 hμ₀ l k i
    have habs : |d i| ≤ 2 * rMax := by
      calc |mdp.reward i s a - localTDMu mdp φ A β K ω w₀ μ₀ l k i|
          ≤ |mdp.reward i s a| + |localTDMu mdp φ A β K ω w₀ μ₀ l k i| := abs_sub _ _
        _ ≤ rMax + rMax := add_le_add hr_i hμ_i
        _ = 2 * rMax := by ring
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hd_norm : ‖d‖ ≤ 2 * Real.sqrt N * rMax := by
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin N, ‖d i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin N, (2 * rMax) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hd_entry i)
      _ = Real.sqrt ((N : ℝ) * (2 * rMax) ^ 2) := by
          simp [Finset.sum_const]
      _ = Real.sqrt N * Real.sqrt ((2 * rMax) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
      _ = Real.sqrt N * (2 * rMax) := by rw [Real.sqrt_sq (by linarith)]
      _ = 2 * Real.sqrt N * rMax := by ring
  calc matL2Norm (tdNoiseMat mdp φ A β K ω w₀ μ₀ l k)
      = |β| * matL2Norm (outerMat (φ s) d) := matL2Norm_smul β (outerMat (φ s) d)
    _ = β * matL2Norm (outerMat (φ s) d) := by rw [abs_of_nonneg hβ0]
    _ ≤ β * (‖φ s‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (matL2Norm_outerMat_le (φ s) d) hβ0
    _ ≤ β * (1 * (2 * Real.sqrt N * rMax)) := by
        gcongr
        exact hφ s
    _ = 2 * β * Real.sqrt N * rMax := by ring

/-- Elementary exponential linearization: `(1 + 2\beta)^K \le 1 + 4\beta K` whenever
`0 \le \beta` and `\beta K \le 1/2` (Appendix C, Eq. 1978). -/
theorem one_add_two_mul_pow_le (β : ℝ) (K : ℕ) (hβ : 0 ≤ β) (hβK : β * (K : ℝ) ≤ 1 / 2) :
    (1 + 2 * β) ^ K ≤ 1 + 4 * β * (K : ℝ) := by
  let y : ℝ := 2 * β * (K : ℝ)
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy1 : y ≤ 1 := by dsimp only [y]; linarith
  have h1 : (1 + 2 * β) ^ K ≤ Real.exp y := by
    have hle : 1 + 2 * β ≤ Real.exp (2 * β) := by linarith [Real.add_one_le_exp (2 * β)]
    calc (1 + 2 * β) ^ K
        ≤ (Real.exp (2 * β)) ^ K := pow_le_pow_left₀ (by linarith) hle K
      _ = Real.exp ((K : ℝ) * (2 * β)) := (Real.exp_nat_mul (2 * β) K).symm
      _ = Real.exp y := by dsimp only [y]; ring_nf
  have hconv : Real.exp y ≤ (1 - y) * Real.exp 0 + y * Real.exp 1 := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hy1) hy0 (by ring)
    simpa [smul_eq_mul] using h
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp y ≤ 1 + 2 * y := by
    rw [Real.exp_zero, mul_one] at hconv
    nlinarith
  have h3 : 1 + 2 * y = 1 + 4 * β * (K : ℝ) := by dsimp only [y]; ring
  linarith

/-- One-step inner-loop consensus-error matrix recursion:
`Q_{l, k+1} = B_{l, k} Q_{l, k} + C_{l, k} (I - J_N)`. -/
theorem consensusErrorMatrix_step_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) :
    consensusErrorMatrix mdp φ A β K ω w₀ μ₀ l (k + 1) =
      tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
          consensusErrorMatrix mdp φ A β K ω w₀ μ₀ l k +
        tdNoiseMat mdp φ A β K ω w₀ μ₀ l k * (1 - uniformMat N) := by
  let t := l * K + k
  let s := (ω t).1
  let a := (ω t).2
  let s' := (ω (t + 1)).1
  ext r i
  simp only [Matrix.add_apply, Matrix.mul_apply, consensusErrorMatrix_apply, consensusErrorVec_eq,
    PiLp.sub_apply, localTDW_step_succ, localTDAvgW_step_succ, tdUpdateStep_fst, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hB :
      ∑ c : Fin n, tdStepMat φ β s s' r c *
          (localTDW mdp φ A β K ω w₀ μ₀ l k i c - localTDAvgW mdp φ A β K ω w₀ μ₀ l k c) =
        (localTDW mdp φ A β K ω w₀ μ₀ l k i r - localTDAvgW mdp φ A β K ω w₀ μ₀ l k r) +
          β * (⟪φ s', localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ -
            ⟪φ s, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ -
            (⟪φ s', localTDAvgW mdp φ A β K ω w₀ μ₀ l k⟫ -
              ⟪φ s, localTDAvgW mdp φ A β K ω w₀ μ₀ l k⟫)) * φ s r := by
    let q : EuclideanSpace ℝ (Fin n) :=
      localTDW mdp φ A β K ω w₀ μ₀ l k i - localTDAvgW mdp φ A β K ω w₀ μ₀ l k
    have hq_sub : ∀ c : Fin n,
        localTDW mdp φ A β K ω w₀ μ₀ l k i c - localTDAvgW mdp φ A β K ω w₀ μ₀ l k c = q c :=
      fun _ ↦ rfl
    simp_rw [hq_sub]
    have hinner :
        ⟪φ s' - φ s, q⟫ =
          ⟪φ s', localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ -
            ⟪φ s, localTDW mdp φ A β K ω w₀ μ₀ l k i⟫ -
            (⟪φ s', localTDAvgW mdp φ A β K ω w₀ μ₀ l k⟫ -
              ⟪φ s, localTDAvgW mdp φ A β K ω w₀ μ₀ l k⟫) := by
      simp only [q, inner_sub_left, inner_sub_right]
    rw [← hinner]
    have hinner_sum : ⟪φ s' - φ s, q⟫ = ∑ c : Fin n, (φ s' c - φ s c) * q c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    simp only [tdStepMat, outerMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, PiLp.sub_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ c : Fin n, (if r = c then (1 : ℝ) else 0) * q c = q r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [h1, hinner_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hC :
      ∑ j : Fin N, tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j * (1 - uniformMat N) j i =
        β * (mdp.reward i s a - localTDMu mdp φ A β K ω w₀ μ₀ l k i -
          (avgReward mdp s a - localTDAvgMu mdp φ A β K ω w₀ μ₀ l k)) * φ s r := by
    have hsplit :
        ∑ j : Fin N, tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j * (1 - uniformMat N) j i =
          (∑ j : Fin N, tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j *
              (if j = i then (1 : ℝ) else 0)) -
            ∑ j : Fin N, tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j * (N : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.one_apply, uniformMat_apply, mul_sub]
    rw [hsplit]
    have h1 :
        ∑ j : Fin N, tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j * (if j = i then (1 : ℝ) else 0) =
          β * (φ s r * (mdp.reward i s a - localTDMu mdp φ A β K ω w₀ μ₀ l k i)) := by
      rw [Finset.sum_eq_single i]
      · simp [tdNoiseMat, outerMat, s, a, t]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 :
        ∑ j : Fin N, tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j * (N : ℝ)⁻¹ =
          β * φ s r * (avgReward mdp s a - localTDAvgMu mdp φ A β K ω w₀ μ₀ l k) := by
      have hterm : ∀ j : Fin N,
          tdNoiseMat mdp φ A β K ω w₀ μ₀ l k r j * (N : ℝ)⁻¹ =
            (β * φ s r * (N : ℝ)⁻¹) *
              (mdp.reward j s a - localTDMu mdp φ A β K ω w₀ μ₀ l k j) := fun j ↦ by
        simp only [tdNoiseMat, outerMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, s, a, t]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, avgReward_eq, localTDAvgMu_eq]
      ring
    rw [h1, h2]
    ring
  rw [hB, hC]
  ring

/-- Consensus-step matrix recursion `Q_{l+1, 0} = Q_{l, K} A^\top`. -/
theorem consensusErrorMatrix_succ_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (hds : A ∈ doublyStochastic ℝ (Fin N)) (l : ℕ) :
    consensusErrorMatrix mdp φ A β K ω w₀ μ₀ (l + 1) 0 =
      consensusErrorMatrix mdp φ A β K ω w₀ μ₀ l K * Aᵀ := by
  ext r i
  simp only [consensusErrorMatrix_apply, consensusErrorVec_eq, Matrix.mul_apply,
    Matrix.transpose_apply, localTDW_succ_zero, localTDAvgW_succ_zero mdp φ A β K ω w₀ μ₀ hds l,
    PiLp.sub_apply]
  have hsum : (∑ j : Fin N, A i j • localTDW mdp φ A β K ω w₀ μ₀ l K j) r =
      ∑ j : Fin N, A i j * localTDW mdp φ A β K ω w₀ μ₀ l K j r := by
    simp [smul_eq_mul]
  rw [hsum]
  have hrow : ∑ j : Fin N, A i j = 1 := sum_row_of_mem_doublyStochastic hds i
  calc (∑ j : Fin N, A i j * localTDW mdp φ A β K ω w₀ μ₀ l K j r) -
          localTDAvgW mdp φ A β K ω w₀ μ₀ l K r
      = (∑ j : Fin N, A i j * localTDW mdp φ A β K ω w₀ μ₀ l K j r) -
          (∑ j : Fin N, A i j) * localTDAvgW mdp φ A β K ω w₀ μ₀ l K r := by rw [hrow, one_mul]
    _ = ∑ j : Fin N, (localTDW mdp φ A β K ω w₀ μ₀ l K j r -
          localTDAvgW mdp φ A β K ω w₀ μ₀ l K r) * A i j := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Columns of `initConsensusErrorMatrix w₀` sum to `0`, so `Q_{0,0} J_N = 0` for `N ≥ 1`. -/
theorem initConsensusErrorMatrix_mul_uniformMat (w₀ : Fin N → EuclideanSpace ℝ (Fin n))
    (hN : 1 ≤ N) :
    initConsensusErrorMatrix w₀ * uniformMat N = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext r j
  simp only [Matrix.mul_apply, initConsensusErrorMatrix_apply, uniformMat_apply, Matrix.zero_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcoord : (∑ i : Fin N, w₀ i) r = ∑ i : Fin N, w₀ i r := by simp
  rw [hcoord, mul_inv_cancel₀ hN_ne, one_mul, sub_self, zero_mul]

/-- Cumulative product `B_{l, k-1} \cdots B_{l, 0}` inside round `l`. -/
private def innerProdB (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (l : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 * innerProdB φ β K ω l k

/-- Cumulative inner-loop noise `\sum_{t=0}^{k-1} (\prod_{\tilde{t}>t} B_{l,\tilde{t}}) C_{l,t}`. -/
private def innerNoiseSum (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) : ℕ → Matrix (Fin n) (Fin N) ℝ
  | 0 => 0
  | k + 1 =>
      tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
          innerNoiseSum mdp φ A β K ω w₀ μ₀ l k +
        tdNoiseMat mdp φ A β K ω w₀ μ₀ l k

/-- Unrolled inner-loop formula `Q_{l, k} = B^{(l)}_k Q_{l, 0} + \tilde{C}^{(l)}_k (I - J_N)`. -/
private theorem consensusErrorMatrix_inner_unroll (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) :
    consensusErrorMatrix mdp φ A β K ω w₀ μ₀ l k =
      innerProdB φ β K ω l k * consensusErrorMatrix mdp φ A β K ω w₀ μ₀ l 0 +
        innerNoiseSum mdp φ A β K ω w₀ μ₀ l k * (1 - uniformMat N) := by
  induction k with
  | zero => simp [innerProdB, innerNoiseSum]
  | succ k ih =>
    rw [consensusErrorMatrix_step_succ, ih, innerProdB, innerNoiseSum]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]

private theorem matL2Norm_innerProdB_le (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (hβ : 0 ≤ β) (l k : ℕ) :
    matL2Norm (innerProdB φ β K ω l k) ≤ (1 + 2 * β) ^ k := by
  induction k with
  | zero => simpa [innerProdB] using matL2Norm_one_le (m := Fin n)
  | succ k ih =>
    rw [innerProdB, pow_succ']
    calc matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
            innerProdB φ β K ω l k)
        ≤ matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1) *
            matL2Norm (innerProdB φ β K ω l k) := matL2Norm_mul_le _ _
      _ ≤ (1 + 2 * β) * (1 + 2 * β) ^ k :=
          mul_le_mul (matL2Norm_tdStepMat_le φ β _ _ hφ hβ) ih (matL2Norm_nonneg _) (by linarith)

private theorem matL2Norm_innerNoiseSum_le (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (rMax : ℝ) (hr : HasBoundedRewards mdp rMax) (hφ : ∀ u : S, ‖φ u‖ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hμ₀ : ∀ i : Fin N, |μ₀ i| ≤ rMax) (l k : ℕ) :
    matL2Norm (innerNoiseSum mdp φ A β K ω w₀ μ₀ l k) ≤
      ((1 + 2 * β) ^ k - 1) * Real.sqrt N * rMax := by
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  induction k with
  | zero => simp [innerNoiseSum]
  | succ k ih =>
    rw [innerNoiseSum]
    have hB := matL2Norm_tdStepMat_le φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 hφ hβ0
    have hC := matL2Norm_tdNoiseMat_le mdp φ A β K ω w₀ μ₀ rMax hr hφ hβ0 hβ1 hμ₀ l k
    have hprod :
        matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l k) ≤
          (1 + 2 * β) * (((1 + 2 * β) ^ k - 1) * Real.sqrt N * rMax) := by
      calc matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
              innerNoiseSum mdp φ A β K ω w₀ μ₀ l k)
          ≤ matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1) *
              matL2Norm (innerNoiseSum mdp φ A β K ω w₀ μ₀ l k) := matL2Norm_mul_le _ _
        _ ≤ (1 + 2 * β) * (((1 + 2 * β) ^ k - 1) * Real.sqrt N * rMax) :=
            mul_le_mul hB ih (matL2Norm_nonneg _) (by linarith)
    calc matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l k + tdNoiseMat mdp φ A β K ω w₀ μ₀ l k)
        ≤ matL2Norm (tdStepMat φ β (ω (l * K + k)).1 (ω (l * K + k + 1)).1 *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l k) +
            matL2Norm (tdNoiseMat mdp φ A β K ω w₀ μ₀ l k) := matL2Norm_add_le _ _
      _ ≤ (1 + 2 * β) * (((1 + 2 * β) ^ k - 1) * Real.sqrt N * rMax) +
            2 * β * Real.sqrt N * rMax := add_le_add hprod hC
      _ = ((1 + 2 * β) ^ (k + 1) - 1) * Real.sqrt N * rMax := by rw [pow_succ']; ring

/-- Multi-round product `B^{(l+m-1)}_K \cdots B^{(l)}_K`. -/
private def multiRoundProdB (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (l : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | m + 1 => innerProdB φ β K ω (l + m) K * multiRoundProdB φ β K ω l m

private theorem matL2Norm_multiRoundProdB_le (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (hβ : 0 ≤ β)
    (hβK : β * (K : ℝ) ≤ 1 / 2) (l m : ℕ) :
    matL2Norm (multiRoundProdB φ β K ω l m) ≤ (1 + 4 * β * (K : ℝ)) ^ m := by
  have h14 : 0 ≤ 1 + 4 * β * (K : ℝ) := by positivity
  induction m with
  | zero => simpa [multiRoundProdB] using matL2Norm_one_le (m := Fin n)
  | succ m ih =>
    rw [multiRoundProdB, pow_succ']
    have hround : matL2Norm (innerProdB φ β K ω (l + m) K) ≤ 1 + 4 * β * (K : ℝ) :=
      (matL2Norm_innerProdB_le φ β K ω hφ hβ (l + m) K).trans (one_add_two_mul_pow_le β K hβ hβK)
    calc matL2Norm (innerProdB φ β K ω (l + m) K * multiRoundProdB φ β K ω l m)
        ≤ matL2Norm (innerProdB φ β K ω (l + m) K) *
            matL2Norm (multiRoundProdB φ β K ω l m) := matL2Norm_mul_le _ _
      _ ≤ (1 + 4 * β * (K : ℝ)) * (1 + 4 * β * (K : ℝ)) ^ m :=
          mul_le_mul hround ih (matL2Norm_nonneg _) h14

/-- Unrolled outer-loop consensus-error representation after `L` communication rounds
(Appendix C, Eq. 1943). -/
private theorem consensusErrorMatrix_outer_unroll (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (hds : A ∈ doublyStochastic ℝ (Fin N)) (L : ℕ) :
    consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0 =
      multiRoundProdB φ β K ω 0 L * initConsensusErrorMatrix w₀ * Aᵀ ^ L +
        ∑ l ∈ Finset.range L,
          multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * ((1 - uniformMat N) * Aᵀ ^ (L - l)) := by
  induction L with
  | zero =>
    simp [multiRoundProdB, consensusErrorMatrix_zero_zero]
  | succ L ih =>
    rw [consensusErrorMatrix_succ_zero mdp φ A β K ω w₀ μ₀ hds L,
      consensusErrorMatrix_inner_unroll, ih]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have hfirst :
        innerProdB φ β K ω L K * (multiRoundProdB φ β K ω 0 L *
            initConsensusErrorMatrix w₀ * Aᵀ ^ L) * Aᵀ =
          multiRoundProdB φ β K ω 0 (L + 1) * initConsensusErrorMatrix w₀ * Aᵀ ^ (L + 1) := by
      have hB : multiRoundProdB φ β K ω 0 (L + 1) =
          innerProdB φ β K ω L K * multiRoundProdB φ β K ω 0 L := by
        simp [multiRoundProdB]
      rw [hB, pow_succ]
      simp only [Matrix.mul_assoc]
    have hsum :
        innerProdB φ β K ω L K *
            (∑ l ∈ Finset.range L,
              multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
                innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * ((1 - uniformMat N) * Aᵀ ^ (L - l))) *
            Aᵀ +
          innerNoiseSum mdp φ A β K ω w₀ μ₀ L K * (1 - uniformMat N) * Aᵀ =
        ∑ l ∈ Finset.range (L + 1),
          multiRoundProdB φ β K ω (l + 1) (L + 1 - 1 - l) *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l K *
            ((1 - uniformMat N) * Aᵀ ^ (L + 1 - l)) := by
      rw [Finset.sum_range_succ, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlL : l < L := Finset.mem_range.mp hl
        have hsub1 : L + 1 - 1 - l = (L - 1 - l) + 1 := by omega
        have hsub2 : L + 1 - l = (L - l) + 1 := by omega
        have hidx : (l + 1) + (L - 1 - l) = L := by omega
        rw [hsub1, hsub2, multiRoundProdB, hidx, pow_succ]
        simp only [Matrix.mul_assoc]
      · simp [multiRoundProdB, Matrix.mul_assoc]
    rw [hfirst, add_assoc, hsum]

/-- **Lemma 1 (`lem: con_err`, L984–993)**: Under Assumptions 2–4, `N ≥ 2`, `K ≥ 1`, initial
tracker bound `∀ i, |μ₀ i| ≤ rMax`, and strict step-size condition
`0 < β * K < min (1/2) (η^{N-1} / (4 (1 - η^{N-1})))`, the contraction factor
`\rho = (1 + 4\beta K)(1 - \eta^{N-1})` satisfies `0 < \rho < 1`, and for every trajectory `\omega`
and every communication round `L`,
`\|Q_{L,0}\|_2 \le \kappa_1 \rho^L \|Q_{0,0}\|_2 + \frac{\kappa_2 \beta K}{1 - \rho}`. -/
theorem consensusError_norm_bound (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (η rMax β : ℝ)
    (K L : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hr : HasBoundedRewards mdp rMax)
    (hA : IsConsensusWeightMatrix mdp A η)
    (hφ : IsValidFeatureMap φ)
    (hβ_pos : 0 < β)
    (hβK_lt : β * (K : ℝ) < min (1 / 2) (η ^ (N - 1) / (4 * (1 - η ^ (N - 1)))))
    (hμ₀ : ∀ i : Fin N, |μ₀ i| ≤ rMax) :
    0 < consensusRho N K η β ∧ consensusRho N K η β < 1 ∧
      matL2Norm (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0) ≤
        consensusKappa1 N η * consensusRho N K η β ^ L *
            matL2Norm (initConsensusErrorMatrix w₀) +
          consensusKappa2 N η rMax * β * (K : ℝ) / (1 - consensusRho N K η β) := by
  obtain ⟨hη_pos, -, hds, -, -⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hA
  have hη_half : η ≤ 1 / 2 := eta_le_half_of_consensus mdp A η hN hA
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have hφ_bd : ∀ u : S, ‖φ u‖ ≤ 1 := ((isValidFeatureMap_iff φ).mp hφ).1
  let x : ℝ := η ^ (N - 1)
  have hx_pos : 0 < x := pow_pos hη_pos (N - 1)
  have hx_le_half : x ≤ 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (pow_le_pow_left₀ hη_pos.le hη_half (N - 1)).trans (by simpa using h1)
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_le1 : 1 - x ≤ 1 := by linarith
  have hβK_half : β * (K : ℝ) < 1 / 2 := lt_of_lt_of_le hβK_lt (min_le_left _ _)
  have hβK_eta : β * (K : ℝ) < x / (4 * (1 - x)) := lt_of_lt_of_le hβK_lt (min_le_right _ _)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hβ_le1 : β ≤ 1 := by nlinarith
  let ρ : ℝ := consensusRho N K η β
  have hρ_def : ρ = (1 + 4 * β * (K : ℝ)) * (1 - x) := by
    simp [ρ, consensusRho_eq, x]
  have hρ_pos : 0 < ρ := by
    rw [hρ_def]
    have h14 : 0 < 1 + 4 * β * (K : ℝ) := by positivity
    exact mul_pos h14 h1mx_pos
  have hρ_lt1 : ρ < 1 := by
    rw [hρ_def]
    have hmul : 4 * (β * (K : ℝ)) * (1 - x) < x := by
      have h := (lt_div_iff₀ (by positivity : 0 < 4 * (1 - x))).mp hβK_eta
      linarith
    nlinarith
  refine ⟨hρ_pos, hρ_lt1, ?_⟩
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hAT_ds : Aᵀ ∈ doublyStochastic ℝ (Fin N) := transpose_mem_doublyStochastic_iff.mpr hds
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2N_le_k1 : 2 * (N : ℝ) ≤ consensusKappa1 N η := by
    rw [consensusKappa1_eq]
    have hinv_nn : 0 ≤ x⁻¹ := inv_nonneg.mpr hx_pos.le
    have hnum : 2 * (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 * (1 + x⁻¹) := by nlinarith
    have hdiv : 2 * (N : ℝ) * (1 - x) ≤ 2 * (N : ℝ) ^ 2 * (1 + x⁻¹) := by nlinarith
    exact (le_div_iff₀ h1mx_pos).mpr hdiv
  have h2N_le_k2fac : 2 * (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 * (1 + x⁻¹) := by
    have hinv_nn : 0 ≤ x⁻¹ := inv_nonneg.mpr hx_pos.le
    nlinarith
  -- Bound Term 1
  have hQ0_id :
      initConsensusErrorMatrix w₀ * Aᵀ ^ L =
        initConsensusErrorMatrix w₀ * (Aᵀ ^ L - uniformMat N) := by
    rw [Matrix.mul_sub, initConsensusErrorMatrix_mul_uniformMat w₀ (by omega), sub_zero]
  have hterm1 :
      matL2Norm (multiRoundProdB φ β K ω 0 L * initConsensusErrorMatrix w₀ * Aᵀ ^ L) ≤
        consensusKappa1 N η * ρ ^ L * matL2Norm (initConsensusErrorMatrix w₀) := by
    rw [Matrix.mul_assoc, hQ0_id]
    have hB := matL2Norm_multiRoundProdB_le φ β K ω hφ_bd hβ_pos.le hβK_half.le 0 L
    have hA_pow := matL2Norm_pow_sub_uniformMat_le mdp A η hN hA L
    have hstep1 :
        matL2Norm (multiRoundProdB φ β K ω 0 L *
            (initConsensusErrorMatrix w₀ * (Aᵀ ^ L - uniformMat N))) ≤
          matL2Norm (multiRoundProdB φ β K ω 0 L) *
            (matL2Norm (initConsensusErrorMatrix w₀) *
              matL2Norm (Aᵀ ^ L - uniformMat N)) := by
      exact (matL2Norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (matL2Norm_mul_le _ _) (matL2Norm_nonneg _))
    have hstep2 :
        matL2Norm (multiRoundProdB φ β K ω 0 L) *
            (matL2Norm (initConsensusErrorMatrix w₀) *
              matL2Norm (Aᵀ ^ L - uniformMat N)) ≤
          (1 + 4 * β * (K : ℝ)) ^ L *
            (matL2Norm (initConsensusErrorMatrix w₀) * (2 * (N : ℝ) * (1 - x) ^ L)) := by
      refine mul_le_mul hB
        (mul_le_mul_of_nonneg_left hA_pow (matL2Norm_nonneg _))
        (mul_nonneg (matL2Norm_nonneg _) (matL2Norm_nonneg _))
        (pow_nonneg (by positivity) L)
    have hstep3 :
        (1 + 4 * β * (K : ℝ)) ^ L *
            (matL2Norm (initConsensusErrorMatrix w₀) * (2 * (N : ℝ) * (1 - x) ^ L)) =
          (2 * (N : ℝ)) * ρ ^ L * matL2Norm (initConsensusErrorMatrix w₀) := by
      rw [hρ_def, mul_pow]
      ring
    have hstep4 :
        (2 * (N : ℝ)) * ρ ^ L * matL2Norm (initConsensusErrorMatrix w₀) ≤
          consensusKappa1 N η * ρ ^ L * matL2Norm (initConsensusErrorMatrix w₀) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2N_le_k1 (pow_nonneg hρ_pos.le L))
        (matL2Norm_nonneg _)
    exact hstep1.trans (hstep2.trans (by linarith))
  -- Bound Term 2
  have hterm2_each : ∀ l ∈ Finset.range L,
      matL2Norm (multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
          innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * ((1 - uniformMat N) * Aᵀ ^ (L - l))) ≤
        consensusKappa2 N η rMax * β * (K : ℝ) * ρ ^ (L - 1 - l) := by
    intro l hl
    have hlL : l < L := Finset.mem_range.mp hl
    have hpow_ds : Aᵀ ^ (L - l) ∈ doublyStochastic ℝ (Fin N) := pow_mem hAT_ds (L - l)
    have hproj : (1 - uniformMat N) * Aᵀ ^ (L - l) = Aᵀ ^ (L - l) - uniformMat N := by
      rw [Matrix.sub_mul, Matrix.one_mul, uniformMat_mul_of_mem_doublyStochastic hpow_ds]
    rw [hproj]
    have hB := matL2Norm_multiRoundProdB_le φ β K ω hφ_bd hβ_pos.le hβK_half.le (l + 1) (L - 1 - l)
    have hC0 := matL2Norm_innerNoiseSum_le mdp φ A β K ω w₀ μ₀ rMax hr hφ_bd hβ_pos.le hβ_le1
      hμ₀ l K
    have hC : matL2Norm (innerNoiseSum mdp φ A β K ω w₀ μ₀ l K) ≤
        4 * β * (K : ℝ) * Real.sqrt N * rMax := by
      have hlin := one_add_two_mul_pow_le β K hβ_pos.le hβK_half.le
      have hsub : (1 + 2 * β) ^ K - 1 ≤ 4 * β * (K : ℝ) := by linarith
      calc matL2Norm (innerNoiseSum mdp φ A β K ω w₀ μ₀ l K)
          ≤ ((1 + 2 * β) ^ K - 1) * Real.sqrt N * rMax := hC0
        _ ≤ (4 * β * (K : ℝ)) * Real.sqrt N * rMax := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsub (Real.sqrt_nonneg _)) hrMax_pos.le
        _ = 4 * β * (K : ℝ) * Real.sqrt N * rMax := by ring
    have hA_pow0 := matL2Norm_pow_sub_uniformMat_le mdp A η hN hA (L - l)
    have hA_pow : matL2Norm (Aᵀ ^ (L - l) - uniformMat N) ≤
        2 * (N : ℝ) ^ 2 * (1 + x⁻¹) * (1 - x) ^ (L - 1 - l) := by
      have hdec : L - l = (L - 1 - l) + 1 := by omega
      calc matL2Norm (Aᵀ ^ (L - l) - uniformMat N)
          ≤ 2 * (N : ℝ) * (1 - x) ^ (L - l) := hA_pow0
        _ = 2 * (N : ℝ) * ((1 - x) ^ (L - 1 - l) * (1 - x)) := by rw [hdec, pow_succ]
        _ ≤ 2 * (N : ℝ) * ((1 - x) ^ (L - 1 - l) * 1) := by
            gcongr
        _ = 2 * (N : ℝ) * (1 - x) ^ (L - 1 - l) := by rw [mul_one]
        _ ≤ (2 * (N : ℝ) ^ 2 * (1 + x⁻¹)) * (1 - x) ^ (L - 1 - l) :=
            mul_le_mul_of_nonneg_right h2N_le_k2fac (pow_nonneg h1mx_pos.le _)
    have hmul3 :
        matL2Norm (multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * (Aᵀ ^ (L - l) - uniformMat N)) ≤
          ((1 + 4 * β * (K : ℝ)) ^ (L - 1 - l) * (4 * β * (K : ℝ) * Real.sqrt N * rMax)) *
            (2 * (N : ℝ) ^ 2 * (1 + x⁻¹) * (1 - x) ^ (L - 1 - l)) := by
      have h12 :
          matL2Norm (multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
              innerNoiseSum mdp φ A β K ω w₀ μ₀ l K) ≤
            (1 + 4 * β * (K : ℝ)) ^ (L - 1 - l) * (4 * β * (K : ℝ) * Real.sqrt N * rMax) :=
        (matL2Norm_mul_le _ _).trans
          (mul_le_mul hB hC (matL2Norm_nonneg _) (pow_nonneg (by positivity) _))
      exact (matL2Norm_mul_le _ _).trans
        (mul_le_mul h12 hA_pow (matL2Norm_nonneg _) (by positivity))
    have hident :
        ((1 + 4 * β * (K : ℝ)) ^ (L - 1 - l) * (4 * β * (K : ℝ) * Real.sqrt N * rMax)) *
            (2 * (N : ℝ) ^ 2 * (1 + x⁻¹) * (1 - x) ^ (L - 1 - l)) =
          consensusKappa2 N η rMax * β * (K : ℝ) * ρ ^ (L - 1 - l) := by
      rw [consensusKappa2_eq, hρ_def, mul_pow]
      dsimp only [x]
      ring
    linarith
  have hgeom : ∑ l ∈ Finset.range L, ρ ^ (L - 1 - l) ≤ 1 / (1 - ρ) := by
    have hrefl : ∑ l ∈ Finset.range L, ρ ^ (L - 1 - l) = ∑ m ∈ Finset.range L, ρ ^ m :=
      Finset.sum_range_reflect (fun m ↦ ρ ^ m) L
    rw [hrefl, geom_sum_eq hρ_lt1.ne]
    have hnum : (ρ ^ L - 1) / (ρ - 1) = (1 - ρ ^ L) / (1 - ρ) := by
      have h1 : ρ - 1 ≠ 0 := by linarith
      have h2 : 1 - ρ ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    rw [hnum]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le L]) h1mρ_pos.le
  have hk2_nn : 0 ≤ consensusKappa2 N η rMax * β * (K : ℝ) := by
    rw [consensusKappa2_eq]
    have hinv_nn : 0 ≤ (η ^ (N - 1))⁻¹ := inv_nonneg.mpr hx_pos.le
    positivity
  have hterm2 :
      matL2Norm (∑ l ∈ Finset.range L,
          multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
            innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * ((1 - uniformMat N) * Aᵀ ^ (L - l))) ≤
        consensusKappa2 N η rMax * β * (K : ℝ) / (1 - ρ) := by
    calc matL2Norm (∑ l ∈ Finset.range L,
            multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
              innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * ((1 - uniformMat N) * Aᵀ ^ (L - l)))
        ≤ ∑ l ∈ Finset.range L,
            matL2Norm (multiRoundProdB φ β K ω (l + 1) (L - 1 - l) *
              innerNoiseSum mdp φ A β K ω w₀ μ₀ l K * ((1 - uniformMat N) * Aᵀ ^ (L - l))) :=
          matL2Norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range L, consensusKappa2 N η rMax * β * (K : ℝ) * ρ ^ (L - 1 - l) :=
          Finset.sum_le_sum hterm2_each
      _ = consensusKappa2 N η rMax * β * (K : ℝ) * ∑ l ∈ Finset.range L, ρ ^ (L - 1 - l) := by
          rw [← Finset.mul_sum]
      _ ≤ consensusKappa2 N η rMax * β * (K : ℝ) * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hgeom hk2_nn
      _ = consensusKappa2 N η rMax * β * (K : ℝ) / (1 - ρ) := by ring
  rw [consensusErrorMatrix_outer_unroll mdp φ A β K ω w₀ μ₀ hds L]
  exact (matL2Norm_add_le _ _).trans (add_le_add hterm1 hterm2)

end ConsensusErrorLemma

end Papers.arxiv_2403_15935

end
end
