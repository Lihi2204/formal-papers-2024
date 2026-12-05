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

public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2403_15935.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Markov Chain Mixing, Steady-State Objective, and Lyapunov Stability (`arXiv:2403.15935`)

This module establishes the ergodic, mixing, and ODE-stability foundations for
`arXiv:2403.15935` (Sections 3.1, 3.2, 5, and Appendix A):

1. **Finite-state Dobrushin mixing bridge** via `CslibFrontier.Probability.MarkovChain.Mixing`
   (shared with `ConsensusError.lean` for Nedić–Ozdaglar Proposition 1).
2. **Stationary distribution and geometric mixing (Assumption 1, Levin–Peres Theorem 4.9)**:
   `IsIrreducibleAperiodic` implies primitivity of `P^\pi`, existence and uniqueness of a strictly
   positive stationary distribution `d`, and geometric convergence `\sum_{s'} |(P^\pi)^k_{s,s'} -
   d(s')| \le C r^k`.
3. **Equation (1) (`eq: steady_obj`)**: proof that the Cesàro limit of expected average rewards
   along `trajectoryLaw` equals `J_\pi = \sum_s d(s) \bar{R}(s)`.
4. **Mixing time `\tau(\beta) = \mathcal{O}(\log(1/\beta))` (Eq. 6, `eq: mixing time`)**.
5. **Negative definiteness of `\Psi`, invertibility, fixed point `w^*`, Hurwitz property, and
   explicit positive-definite Lyapunov matrix for `\tilde{\Psi}`**.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter Preorder
open scoped BigOperators ENNReal RealInnerProductSpace Cslib.Probability.PMF

namespace Papers.arxiv_2403_15935

/-! ### Finite-State Dobrushin Mixing Bridge -/

section DobrushinBridge

variable {ι : Type*} [Fintype ι]

/-- Convert a real row-stochastic matrix `P \in \mathbb{R}^{|\iota| \times |\iota|}` into a
`Cslib.Probability.MarkovChain ι`. -/
def rowStochasticToMarkovChain [DecidableEq ι] (P : Matrix ι ι ℝ) (hP : P ∈ rowStochastic ℝ ι) :
    Cslib.Probability.MarkovChain ι where
  step i :=
    ⟨fun j ↦ ENNReal.ofReal (P i j), by
      have hnn : ∀ j, 0 ≤ P i j := (mem_rowStochastic.mp hP).1 i
      have hsum : ∑ j : ι, P i j = 1 := by
        have h := congrFun (mem_rowStochastic.mp hP).2 i
        simpa [Matrix.mulVec, dotProduct] using h
      have hsumE : ∑ j : ι, ENNReal.ofReal (P i j) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), hsum, ENNReal.ofReal_one]
      rw [← hsumE]
      exact hasSum_fintype _⟩

/-- One-step entry evaluation of `rowStochasticToMarkovChain`. -/
theorem rowStochasticToMarkovChain_apply_toReal [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : P ∈ rowStochastic ℝ ι) (i j : ι) :
    ((rowStochasticToMarkovChain P hP i) j).toReal = P i j :=
  ENNReal.toReal_ofReal ((mem_rowStochastic.mp hP).1 i j)

/-- `k`-step transition probabilities of `rowStochasticToMarkovChain P` equal `(P ^ k) i j`. -/
theorem rowStochasticToMarkovChain_pow_toReal [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : P ∈ rowStochastic ℝ ι) (k : ℕ) (i j : ι) :
    (((rowStochasticToMarkovChain P hP ^ k) i) j).toReal = (P ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Cslib.Probability.MarkovChain.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [PMF.pure_apply]
    · have hji : j ≠ i := Ne.symm hij
      simp [PMF.pure_apply, hij, hji]
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply, pow_succ, Matrix.mul_apply, PMF.bind_apply,
      tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ENNReal.toReal_mul, ih i u, rowStochasticToMarkovChain_apply_toReal]
    · intro u _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- A real nonnegative probability vector `d` gives a `PMF ι`. -/
def pmfOfProbVec (d : ι → ℝ) (hd_nn : ∀ i, 0 ≤ d i) (hd_sum : ∑ i : ι, d i = 1) : PMF ι :=
  ⟨fun i ↦ ENNReal.ofReal (d i), by
    have hsumE : ∑ i : ι, ENNReal.ofReal (d i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hd_nn i), hd_sum, ENNReal.ofReal_one]
    rw [← hsumE]
    exact hasSum_fintype _⟩

/-- Evaluation of `pmfOfProbVec`. -/
theorem pmfOfProbVec_apply_toReal (d : ι → ℝ) (hd_nn : ∀ i, 0 ≤ d i)
    (hd_sum : ∑ i : ι, d i = 1) (i : ι) :
    (pmfOfProbVec d hd_nn hd_sum i).toReal = d i :=
  ENNReal.toReal_ofReal (hd_nn i)

/-- If `d ᵥ* P = d`, then `pmfOfProbVec d` is stationary for `rowStochasticToMarkovChain P`. -/
theorem isStationary_pmfOfProbVec [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : P ∈ rowStochastic ℝ ι) (d : ι → ℝ) (hd_nn : ∀ i, 0 ≤ d i)
    (hd_sum : ∑ i : ι, d i = 1) (hstat : d ᵥ* P = d) :
    (rowStochasticToMarkovChain P hP).IsStationary (pmfOfProbVec d hd_nn hd_sum) := by
  ext j
  have h1 : (((pmfOfProbVec d hd_nn hd_sum).bind (rowStochasticToMarkovChain P hP)) j).toReal =
      (pmfOfProbVec d hd_nn hd_sum j).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_mul, pmfOfProbVec_apply_toReal,
        rowStochasticToMarkovChain_apply_toReal]
      have hj := congrFun hstat j
      simpa [vecMul, dotProduct] using hj
    · intro i _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1

/-- Total-variation `ℓ_1` sum equals `2 * dist p q`. -/
theorem sum_abs_sub_eq_two_mul_dist (p q : PMF ι) :
    ∑ j : ι, |(p j).toReal - (q j).toReal| = 2 * dist p q := by
  rw [Cslib.Probability.PMF.dist_eq]
  ring

private theorem pmf_sum_toReal_eq_one (p : PMF ι) : ∑ k : ι, (p k).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum (fun k _ ↦ PMF.apply_ne_top p k)]

/-- Every coordinate difference of two PMFs is bounded by their statistical distance `dist p q`. -/
theorem abs_sub_le_dist (p q : PMF ι) (j : ι) :
    |(p j).toReal - (q j).toReal| ≤ dist p q := by
  classical
  have hzero : ∑ k : ι, ((p k).toReal - (q k).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, pmf_sum_toReal_eq_one p, pmf_sum_toReal_eq_one q, sub_self]
  have hsplit : (p j).toReal - (q j).toReal +
      ∑ k ∈ Finset.univ.erase j, ((p k).toReal - (q k).toReal) = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ (p k).toReal - (q k).toReal)
      (Finset.mem_univ j)
    linarith
  have heq : (p j).toReal - (q j).toReal =
      -(∑ k ∈ Finset.univ.erase j, ((p k).toReal - (q k).toReal)) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hle_rest : |(p j).toReal - (q j).toReal| ≤
      ∑ k ∈ Finset.univ.erase j, |(p k).toReal - (q k).toReal| := by
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum_eq : ∑ k : ι, |(p k).toReal - (q k).toReal| =
      |(p j).toReal - (q j).toReal| +
        ∑ k ∈ Finset.univ.erase j, |(p k).toReal - (q k).toReal| :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ |(p k).toReal - (q k).toReal|)
      (Finset.mem_univ j)).symm
  rw [Cslib.Probability.PMF.dist_eq, hsum_eq]
  linarith

/-- Dobrushin minorization bound: if two PMFs on `ι` are everywhere at least `\delta`, then their
statistical distance is at most `1 - |\iota| \delta`. -/
theorem dist_le_one_sub_card_mul_of_forall_le (p q : PMF ι) {δ : ℝ}
    (hp : ∀ k : ι, δ ≤ (p k).toReal) (hq : ∀ k : ι, δ ≤ (q k).toReal) :
    dist p q ≤ 1 - (Fintype.card ι : ℝ) * δ := by
  have hterm : ∀ k : ι,
      |(p k).toReal - (q k).toReal| ≤ ((p k).toReal - δ) + ((q k).toReal - δ) := fun k ↦ by
    have h1 : 0 ≤ (p k).toReal - δ := sub_nonneg.mpr (hp k)
    have h2 : 0 ≤ (q k).toReal - δ := sub_nonneg.mpr (hq k)
    have hsub : (p k).toReal - (q k).toReal = ((p k).toReal - δ) - ((q k).toReal - δ) := by ring
    rw [hsub]
    calc |((p k).toReal - δ) - ((q k).toReal - δ)|
        ≤ |(p k).toReal - δ| + |(q k).toReal - δ| := abs_sub _ _
      _ = ((p k).toReal - δ) + ((q k).toReal - δ) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hsum_le : ∑ k : ι, |(p k).toReal - (q k).toReal| ≤ 2 * (1 - (Fintype.card ι : ℝ) * δ) := by
    calc ∑ k : ι, |(p k).toReal - (q k).toReal|
        ≤ ∑ k : ι, (((p k).toReal - δ) + ((q k).toReal - δ)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k : ι, (p k).toReal - ∑ _k : ι, δ) + (∑ k : ι, (q k).toReal - ∑ _k : ι, δ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 2 * (1 - (Fintype.card ι : ℝ) * δ) := by
          rw [pmf_sum_toReal_eq_one p, pmf_sum_toReal_eq_one q, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
  rw [Cslib.Probability.PMF.dist_eq]
  linarith

/-- Block Dobrushin contraction for a row-stochastic matrix with an entrywise positive `m`-th power:
`d_{\mathrm{TV}}((P^k)_{i,\cdot}, \pi) \le (1 - |\iota|\delta)^{\lfloor k / m \rfloor}`. -/
theorem dist_pow_le_block_contraction [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : P ∈ rowStochastic ℝ ι) (π : PMF ι)
    (hstat : (rowStochasticToMarkovChain P hP).IsStationary π)
    {m : ℕ} {δ : ℝ} (hδ : ∀ i j : ι, δ ≤ (P ^ m) i j) (k : ℕ) (i : ι) :
    dist (((rowStochasticToMarkovChain P hP) ^ k) i) π ≤
      (1 - (Fintype.card ι : ℝ) * δ) ^ (k / m) := by
  let MC := rowStochasticToMarkovChain P hP
  have hpair_m : MC.distPair m ≤ 1 - (Fintype.card ι : ℝ) * δ := by
    have hnn : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by
      rcases isEmpty_or_nonempty ι with hE | ⟨⟨i₀⟩⟩
      · simp [Fintype.card_eq_zero]
      · have h2 := dist_le_one_sub_card_mul_of_forall_le ((MC ^ m) i₀) ((MC ^ m) i₀)
          (fun j ↦ by rw [rowStochasticToMarkovChain_pow_toReal]; exact hδ i₀ j)
          (fun j ↦ by rw [rowStochasticToMarkovChain_pow_toReal]; exact hδ i₀ j)
        exact le_trans dist_nonneg h2
    refine MC.distPair_le (fun x y ↦ ?_) hnn
    exact dist_le_one_sub_card_mul_of_forall_le ((MC ^ m) x) ((MC ^ m) y)
      (fun j ↦ by rw [rowStochasticToMarkovChain_pow_toReal]; exact hδ x j)
      (fun j ↦ by rw [rowStochasticToMarkovChain_pow_toReal]; exact hδ y j)
  have hle_qm : (k / m) * m ≤ k := Nat.div_mul_le_self k m
  calc dist ((MC ^ k) i) π
      ≤ MC.distToStationary π k := MC.dist_le_distToStationary π k i
    _ ≤ MC.distToStationary π ((k / m) * m) := hstat.antitone_distToStationary hle_qm
    _ ≤ MC.distPair ((k / m) * m) := hstat.distToStationary_le_distPair _
    _ ≤ MC.distPair m ^ (k / m) := MC.distPair_mul_le (k / m) m
    _ ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ (k / m) :=
        pow_le_pow_left₀ (MC.distPair_nonneg m) hpair_m (k / m)

end DobrushinBridge

/-! ### Assumption 1: Primitivity, Unique Stationary Distribution & Geometric Mixing -/

section StationaryAndMixing

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)]

/-- Singleton masses of `(stateKernel mdp π ^ k)` equal the entries of
`(stateTransitionMatrix ^ k)`. -/
theorem stateKernel_pow_apply_singleton_toReal [DecidableEq S]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) (k : ℕ) (s s' : S) :
    (((stateKernel mdp π) ^ k) s {s'}).toReal = (stateTransitionMatrix mdp π ^ k) s s' := by
  induction k generalizing s s' with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    change (Kernel.id s {s'}).toReal = if s = s' then 1 else 0
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : s = s'
    · subst h
      simp
    · simp [h]
  | succ k ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ k s (measurableSet_singleton s'), pow_succ,
      Matrix.mul_apply, lintegral_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ENNReal.toReal_mul, ih s u, stateKernel_eq, Kernel.ofPMF_apply_singleton,
        stateTransitionMatrix_apply, mul_comm]
    · intro u _
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Under Assumption 1 (`IsIrreducibleAperiodic`), the induced state transition matrix `P^\pi`
is primitive (`Matrix.IsPrimitive`). -/
theorem stateTransitionMatrix_isPrimitive [DecidableEq S]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (hA : IsIrreducibleAperiodic mdp π) :
    (stateTransitionMatrix mdp π).IsPrimitive := by
  obtain ⟨hirr, haper⟩ := (isIrreducibleAperiodic_iff mdp π).mp hA
  have : Kernel.IsIrreducible Measure.count (stateKernel mdp π) := hirr
  have hev : ∀ p : S × S, ∃ M : ℕ, ∀ m ≥ M, 0 < ((stateKernel mdp π) ^ m) p.1 {p.2} := by
    intro p
    exact Filter.eventually_atTop.mp (haper.eventually_pos_pow_apply_singleton p.1 p.2)
  choose M hM using hev
  let m₀ : ℕ := Finset.univ.sup M + 1
  refine ⟨fun s s' ↦ stateTransitionMatrix_nonneg mdp π s s', m₀, Nat.succ_pos _, fun s s' ↦ ?_⟩
  have hm : M (s, s') ≤ m₀ :=
    (Finset.le_sup (f := M) (Finset.mem_univ (s, s'))).trans (Nat.le_succ _)
  have hposE : 0 < ((stateKernel mdp π) ^ m₀) s {s'} := hM (s, s') m₀ hm
  have hne : ((stateKernel mdp π) ^ m₀) s {s'} ≠ ⊤ := measure_ne_top _ _
  rw [← stateKernel_pow_apply_singleton_toReal]
  exact ENNReal.toReal_pos hposE.ne' hne

/-- Existence and uniqueness of a strictly positive stationary distribution under Assumption 1. -/
theorem exists_unique_stationaryDist [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) :
    ∃! d : S → ℝ, (∀ s, 0 ≤ d s) ∧ (∑ s : S, d s = 1) ∧
      d ᵥ* stateTransitionMatrix mdp π = d := by
  classical
  let P := stateTransitionMatrix mdp π
  have hP_stoch : P ∈ rowStochastic ℝ S := stateTransitionMatrix_mem_rowStochastic mdp π
  have hP_prim : P.IsPrimitive := stateTransitionMatrix_isPrimitive mdp π hA
  have hP_irr : P.IsIrreducible := hP_prim.isIrreducible
  have hPT_irr : Pᵀ.IsIrreducible := hP_irr.transpose
  obtain ⟨r, -, v, hv_pos, hPTv⟩ := hPT_irr.exists_mulVec_eq_smul
  have hsum_pos : 0 < ∑ s : S, v s :=
    Finset.sum_pos (fun s _ ↦ hv_pos s) Finset.univ_nonempty
  have hr_eq : r = 1 := by
    have h1 : (1 : S → ℝ) ⬝ᵥ (Pᵀ *ᵥ v) = (1 : S → ℝ) ⬝ᵥ (r • v) := congrArg _ hPTv
    rw [dotProduct_mulVec, vecMul_transpose, (mem_rowStochastic.mp hP_stoch).2,
      dotProduct_smul, smul_eq_mul] at h1
    have h1v : (1 : S → ℝ) ⬝ᵥ v = ∑ s : S, v s := by simp [dotProduct]
    rw [h1v] at h1
    have hmul : r * (∑ s : S, v s) = 1 * (∑ s : S, v s) := by linarith
    exact mul_right_cancel₀ hsum_pos.ne' hmul
  let d : S → ℝ := (∑ s : S, v s)⁻¹ • v
  have hd_pos : ∀ s, 0 < d s := fun s ↦ mul_pos (inv_pos.mpr hsum_pos) (hv_pos s)
  have hd_sum : ∑ s : S, d s = 1 := by
    simp only [d, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_pos.ne'
  have hd_stat : d ᵥ* P = d := by
    rw [← mulVec_transpose]
    change Pᵀ *ᵥ ((∑ s : S, v s)⁻¹ • v) = (∑ s : S, v s)⁻¹ • v
    rw [mulVec_smul, hPTv, hr_eq, one_smul]
  refine ⟨d, ⟨fun s ↦ (hd_pos s).le, hd_sum, hd_stat⟩, ?_⟩
  intro d' ⟨hd'_nn, hd'_sum, hd'_stat⟩
  have hd'_ne : d' ≠ 0 := by
    intro h0
    simp [h0] at hd'_sum
  have hPTd' : Pᵀ *ᵥ d' = (1 : ℝ) • d' := by
    rw [one_smul, mulVec_transpose, hd'_stat]
  have hPTd : Pᵀ *ᵥ d = (1 : ℝ) • d := by
    rw [one_smul, mulVec_transpose, hd_stat]
  obtain ⟨c, -, hc⟩ := hPT_irr.exists_pos_eq_smul_of_mulVec_eq_smul hd_pos hPTd hd'_nn hd'_ne hPTd'
  have hc1 : c = 1 := by
    have hs : ∑ s : S, d' s = c * ∑ s : S, d s := by
      simp [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hd'_sum, hd_sum, mul_one] at hs
    exact hs.symm
  rw [hc, hc1, one_smul]

/-- The unique stationary distribution `d : S → ℝ` induced by policy `\pi` under Assumption 1. -/
def stationaryDist [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) : S → ℝ :=
  (exists_unique_stationaryDist mdp π hA).choose

/-- `stationaryDist` has nonnegative entries. -/
theorem stationaryDist_nonneg [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) (s : S) :
    0 ≤ stationaryDist mdp π hA s :=
  (exists_unique_stationaryDist mdp π hA).choose_spec.1.1 s

/-- `stationaryDist` sums to `1`. -/
theorem stationaryDist_sum_eq_one [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) :
    ∑ s : S, stationaryDist mdp π hA s = 1 :=
  (exists_unique_stationaryDist mdp π hA).choose_spec.1.2.1

/-- `stationaryDist` is a left fixed vector of `stateTransitionMatrix`. -/
theorem stationaryDist_vecMul [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) :
    stationaryDist mdp π hA ᵥ* stateTransitionMatrix mdp π = stationaryDist mdp π hA :=
  (exists_unique_stationaryDist mdp π hA).choose_spec.1.2.2

/-- Every entry of `stationaryDist` is strictly positive. -/
theorem stationaryDist_pos [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) (s : S) :
    0 < stationaryDist mdp π hA s := by
  classical
  let P := stateTransitionMatrix mdp π
  have hPT_irr : Pᵀ.IsIrreducible :=
    (stateTransitionMatrix_isPrimitive mdp π hA).isIrreducible.transpose
  have hne : stationaryDist mdp π hA ≠ 0 := by
    intro h0
    have hs := stationaryDist_sum_eq_one mdp π hA
    simp [h0] at hs
  have heig : Pᵀ *ᵥ stationaryDist mdp π hA = (1 : ℝ) • stationaryDist mdp π hA := by
    rw [one_smul, mulVec_transpose]
    exact stationaryDist_vecMul mdp π hA
  exact hPT_irr.pos_of_mulVec_eq_smul (stationaryDist_nonneg mdp π hA) hne heig s

/-- Uniqueness of `stationaryDist`. -/
theorem eq_stationaryDist [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π)
    {d : S → ℝ} (hnn : ∀ s, 0 ≤ d s) (hsum : ∑ s : S, d s = 1)
    (hstat : d ᵥ* stateTransitionMatrix mdp π = d) :
    d = stationaryDist mdp π hA :=
  (exists_unique_stationaryDist mdp π hA).choose_spec.2 d ⟨hnn, hsum, hstat⟩

/-- **Geometric mixing (Levin–Peres Theorem 4.9)**: under Assumption 1, the induced finite-state
Markov chain converges geometrically to `stationaryDist` in total variation (`\ell_1`). -/
theorem exists_geometric_mixing [DecidableEq S] [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (hA : IsIrreducibleAperiodic mdp π) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (s : S),
      ∑ s' : S, |(stateTransitionMatrix mdp π ^ k) s s' - stationaryDist mdp π hA s'| ≤
        C * r ^ k := by
  let P := stateTransitionMatrix mdp π
  have hP_stoch : P ∈ rowStochastic ℝ S := stateTransitionMatrix_mem_rowStochastic mdp π
  let d := stationaryDist mdp π hA
  let πd : PMF S := pmfOfProbVec d (stationaryDist_nonneg mdp π hA)
    (stationaryDist_sum_eq_one mdp π hA)
  have hstat : (rowStochasticToMarkovChain P hP_stoch).IsStationary πd :=
    isStationary_pmfOfProbVec P hP_stoch d (stationaryDist_nonneg mdp π hA)
      (stationaryDist_sum_eq_one mdp π hA) (stationaryDist_vecMul mdp π hA)
  obtain ⟨-, m, hm_pos, hm_pos_ent⟩ := stateTransitionMatrix_isPrimitive mdp π hA
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × S ↦ (P ^ m) p.1 p.2)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hm_pos_ent p.1 p.2
  have hδ_le : ∀ i j : S, δ ≤ (P ^ m) i j := fun i j ↦
    Finset.inf'_le (fun p : S × S ↦ (P ^ m) p.1 p.2) (Finset.mem_univ (i, j))
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_lt : 1 - (Fintype.card S : ℝ) * δ < 1 := by
    have : 0 < (Fintype.card S : ℝ) * δ := mul_pos hcard_pos hδ_pos
    linarith
  let γ : ℝ := max (1 / 2) (1 - (Fintype.card S : ℝ) * δ)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγ_lt1 : γ < 1 := max_lt (by norm_num) hγ_lt
  let r : ℝ := γ ^ ((m : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hγ_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt1 (inv_pos.mpr (Nat.cast_pos.mpr hm_pos))
  refine ⟨2 / γ, div_pos two_pos hγ_pos, r, ⟨hr_pos, hr_lt1⟩, fun k s ↦ ?_⟩
  have hdist := dist_pow_le_block_contraction P hP_stoch πd hstat hδ_le k s
  have hγ_pow : (1 - (Fintype.card S : ℝ) * δ) ^ (k / m) ≤ γ ^ (k / m) := by
    have hnn : 0 ≤ 1 - (Fintype.card S : ℝ) * δ := by
      have h0 := dist_pow_le_block_contraction P hP_stoch πd hstat hδ_le m s
      rw [Nat.div_self hm_pos, pow_one] at h0
      exact dist_nonneg.trans h0
    exact pow_le_pow_left₀ hnn (le_max_right _ _) _
  have hr_pow : r ^ k = γ ^ ((k : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le, inv_mul_eq_div]
  have hdiv_le : (k : ℝ) / (m : ℝ) - 1 ≤ (k / m : ℕ) := by
    have hlt : k < (k / m + 1) * m := by
      have hmod := Nat.mod_lt k hm_pos
      have hdm := Nat.div_add_mod k m
      nlinarith
    have hltR : (k : ℝ) < ((k / m : ℕ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [sub_le_iff_le_add]
    exact (div_le_iff₀ hmR).mpr hltR.le
  have hpow_le : γ ^ (k / m) ≤ γ⁻¹ * r ^ k := by
    rw [hr_pow, ← Real.rpow_natCast]
    calc γ ^ ((k / m : ℕ) : ℝ)
        ≤ γ ^ ((k : ℝ) / (m : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt1.le hdiv_le
      _ = γ ^ ((k : ℝ) / (m : ℝ)) / γ := by
          rw [Real.rpow_sub hγ_pos, Real.rpow_one]
      _ = γ⁻¹ * γ ^ ((k : ℝ) / (m : ℝ)) := by ring
  have hsum_eq :
      ∑ s' : S, |(P ^ k) s s' - d s'| =
        2 * dist (((rowStochasticToMarkovChain P hP_stoch) ^ k) s) πd := by
    rw [← sum_abs_sub_eq_two_mul_dist]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [rowStochasticToMarkovChain_pow_toReal, pmfOfProbVec_apply_toReal]
  rw [hsum_eq]
  calc 2 * dist (((rowStochasticToMarkovChain P hP_stoch) ^ k) s) πd
      ≤ 2 * (1 - (Fintype.card S : ℝ) * δ) ^ (k / m) := by linarith
    _ ≤ 2 * γ ^ (k / m) := by linarith
    _ ≤ 2 * (γ⁻¹ * r ^ k) := by linarith
    _ = 2 / γ * r ^ k := by ring

end StationaryAndMixing

/-! ### Trajectory Marginals and Equation (1) (`eq: steady_obj`) -/

section TrajectoryMarginals

variable {N : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
variable [∀ i, DiscreteMeasurableSpace (Act i)]

/-- Time-`0` marginal of `trajectoryLaw`. -/
theorem trajectoryLaw_map_eval_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) :
    (trajectoryLaw mdp π s₀).map (fun ω ↦ ω 0) = (initStateActionPMF π s₀).toMeasure := by
  let X := fun _ : ℕ ↦ S × JointAct Act
  let κ := stateActionPrefixKernel mdp π
  let μ₀ : Measure (X 0) := (initStateActionPMF π s₀).toMeasure
  have hfre : (trajectoryLaw mdp π s₀).map (frestrictLe (π := X) 0) =
      μ₀.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm := by
    rw [trajectoryLaw_eq, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0)]
    have hcomp : (Kernel.traj κ 0).map (frestrictLe (π := X) 0) = Kernel.id := by
      rw [Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    rw [hcomp]
    simp [μ₀, X]
  have hcomp_eval : (fun ω : ℕ → S × JointAct Act ↦ ω 0) =
      (fun w : ∀ i : Finset.Iic 0, X i ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        frestrictLe (π := X) 0 := rfl
  rw [hcomp_eval, ← Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe 0),
    hfre, Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)]
  have hid : ((fun w : ∀ i : Finset.Iic 0, X i ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm) = id := by
    funext x
    simp [MeasurableEquiv.piUnique]
  rw [hid, Measure.map_id]

/-- One-step Markov propagation of the time-`t` marginal of `trajectoryLaw`. -/
theorem trajectoryLaw_map_eval_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) (t : ℕ) :
    (trajectoryLaw mdp π s₀).map (fun ω ↦ ω (t + 1)) =
      (stateActionKernel mdp π) ∘ₘ ((trajectoryLaw mdp π s₀).map (fun ω ↦ ω t)) := by
  let X := fun _ : ℕ ↦ S × JointAct Act
  let κ : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) :=
    stateActionPrefixKernel mdp π
  let μ₀ : Measure (X 0) := (initStateActionPMF π s₀).toMeasure
  have hcp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := X) (μ₀ := μ₀) (κ := κ) (a := t)
  have hsnd : (Kernel.trajMeasure (X := X) μ₀ κ).map (fun ω ↦ ω (t + 1)) =
      κ t ∘ₘ ((Kernel.trajMeasure (X := X) μ₀ κ).map (frestrictLe (π := X) t)) := by
    have h1 := congrArg Measure.snd hcp.symm
    rw [Measure.snd_compProd, Measure.snd,
      Measure.map_map measurable_snd
        ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))] at h1
    exact h1
  rw [trajectoryLaw_eq]
  change (Kernel.trajMeasure (X := X) μ₀ κ).map (fun ω ↦ ω (t + 1)) =
    (stateActionKernel mdp π) ∘ₘ ((Kernel.trajMeasure (X := X) μ₀ κ).map (fun ω ↦ ω t))
  rw [hsnd]
  simp only [κ, stateActionPrefixKernel_eq]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_apply t),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_frestrictLe t)]
  simp [Kernel.comap_apply, frestrictLe]

/-- Exact time-`t` state-action marginal probabilities under `trajectoryLaw`. -/
theorem trajectoryLaw_map_eval_singleton [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) (t : ℕ) (sa : S × JointAct Act) :
    ((trajectoryLaw mdp π s₀).map (fun ω ↦ ω t) {sa}).toReal =
      (stateTransitionMatrix mdp π ^ t) s₀ sa.1 * (jointPolicy π sa.1 sa.2).toReal := by
  induction t generalizing sa with
  | zero =>
    rw [trajectoryLaw_map_eval_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      initStateActionPMF_apply, pow_zero, Matrix.one_apply]
    by_cases h : sa.1 = s₀
    · simp only [h, ↓reduceIte, one_mul]
    · simp only [h, Ne.symm h, ↓reduceIte, zero_mul, ENNReal.toReal_zero]
  | succ t ih =>
    rw [trajectoryLaw_map_eval_succ, Measure.bind_apply (measurableSet_singleton _)
      (Kernel.aemeasurable _), lintegral_fintype, ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_mul, ih, stateActionKernel_eq, Kernel.ofPMF_apply_singleton,
        stateActionStep_apply, ENNReal.toReal_mul]
      rw [Fintype.sum_prod_type, pow_succ, Matrix.mul_apply]
      calc ∑ s : S, ∑ a : JointAct Act,
            ((mdp.transition s a sa.1).toReal * (jointPolicy π sa.1 sa.2).toReal) *
              ((stateTransitionMatrix mdp π ^ t) s₀ s * (jointPolicy π s a).toReal)
          = (∑ s : S, (stateTransitionMatrix mdp π ^ t) s₀ s *
              (∑ a : JointAct Act,
                (jointPolicy π s a).toReal * (mdp.transition s a sa.1).toReal)) *
              (jointPolicy π sa.1 sa.2).toReal := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
        _ = (∑ s : S, (stateTransitionMatrix mdp π ^ t) s₀ s *
              stateTransitionMatrix mdp π s sa.1) * (jointPolicy π sa.1 sa.2).toReal := by
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            rw [stateTransitionMatrix_apply, stateTransitionPMF_apply, ENNReal.toReal_sum]
            · refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [ENNReal.toReal_mul]
            · intro a _
              exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · intro x _
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Exact expectation of any function of `(s_t, a_t)` under `trajectoryLaw`. -/
theorem integral_eval_eq_sum [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) (t : ℕ) (f : S × JointAct Act → ℝ) :
    ∫ ω, f (ω t) ∂trajectoryLaw mdp π s₀ =
      ∑ s : S, (stateTransitionMatrix mdp π ^ t) s₀ s *
        ∑ a : JointAct Act, (jointPolicy π s a).toReal * f (s, a) := by
  have hf_int : Integrable f ((trajectoryLaw mdp π s₀).map (fun ω ↦ ω t)) :=
    Integrable.of_finite
  rw [← integral_map (measurable_pi_apply t).aemeasurable hf_int.aestronglyMeasurable,
    integral_fintype hf_int, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real_def, trajectoryLaw_map_eval_singleton, smul_eq_mul]
  ring

/-- Expected global average reward at step `t` equals `\sum_s (P^\pi)^t_{s_0, s} \bar{R}(s)`. -/
theorem integral_eval_avgReward [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) (t : ℕ) :
    ∫ ω, avgReward mdp (ω t).1 (ω t).2 ∂trajectoryLaw mdp π s₀ =
      ∑ s : S, (stateTransitionMatrix mdp π ^ t) s₀ s * expectedAvgReward mdp π s := by
  simpa [expectedAvgReward_eq] using
    integral_eval_eq_sum mdp π s₀ t (fun sa ↦ avgReward mdp sa.1 sa.2)

/-- **Equation (1) (`eq: steady_obj`)**: Under Assumption 1, the long-term average reward equals the
steady-state objective `J_\pi = \sum_{s \in \mathcal{S}} d(s) \sum_{a \in \mathcal{A}} \pi(a \mid s)
\bar{r}(s, a)`. -/
theorem tendsto_cesaro_avgReward_eq_steadyStateObj [Nonempty S]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (hA : IsIrreducibleAperiodic mdp π) (s₀ : S) :
    Tendsto
      (fun T : ℕ ↦
        (T : ℝ)⁻¹ *
          ∫ ω, (∑ t ∈ Finset.range T, avgReward mdp (ω t).1 (ω t).2)
            ∂trajectoryLaw mdp π s₀)
      atTop (nhds (steadyStateObj mdp π (stationaryDist mdp π hA))) := by
  classical
  let d := stationaryDist mdp π hA
  let J := steadyStateObj mdp π d
  obtain ⟨C, hC_pos, r, ⟨hr_pos, hr_lt1⟩, hmix⟩ := exists_geometric_mixing mdp π hA
  let M : ℝ := ∑ s : S, |expectedAvgReward mdp π s|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun s _ ↦ abs_nonneg (expectedAvgReward mdp π s)
  have hstep : ∀ t : ℕ,
      |∫ ω, avgReward mdp (ω t).1 (ω t).2 ∂trajectoryLaw mdp π s₀ - J| ≤
        M * (C * r ^ t) := fun t ↦ by
    rw [integral_eval_avgReward]
    have hJ : J = ∑ s : S, d s * expectedAvgReward mdp π s := steadyStateObj_eq mdp π d
    rw [hJ, ← Finset.sum_sub_distrib]
    calc |∑ s : S, ((stateTransitionMatrix mdp π ^ t) s₀ s * expectedAvgReward mdp π s -
            d s * expectedAvgReward mdp π s)|
        ≤ ∑ s : S, |((stateTransitionMatrix mdp π ^ t) s₀ s - d s) *
            expectedAvgReward mdp π s| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring_nf
      _ = ∑ s : S, |(stateTransitionMatrix mdp π ^ t) s₀ s - d s| *
            |expectedAvgReward mdp π s| := by
          refine Finset.sum_congr rfl fun s _ ↦ abs_mul _ _
      _ ≤ ∑ s : S, |(stateTransitionMatrix mdp π ^ t) s₀ s - d s| * M := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (expectedAvgReward mdp π u))
            (Finset.mem_univ s)
      _ = (∑ s : S, |(stateTransitionMatrix mdp π ^ t) s₀ s - d s|) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C * r ^ t) * M := mul_le_mul_of_nonneg_right (hmix t s₀) hM_nn
      _ = M * (C * r ^ t) := mul_comm _ _
  have hgeom : ∀ T : ℕ, ∑ t ∈ Finset.range T, r ^ t ≤ (1 - r)⁻¹ := fun T ↦ by
    rw [geom_sum_eq hr_lt1.ne]
    have h1 : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hnum : 1 - r ^ T ≤ 1 := by
      have : 0 ≤ r ^ T := pow_nonneg hr_pos.le T
      linarith
    have hfrac : (r ^ T - 1) / (r - 1) = (1 - r ^ T) / (1 - r) := by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
      field_simp [hne, h1.ne']
      ring
    calc (r ^ T - 1) / (r - 1) = (1 - r ^ T) / (1 - r) := hfrac
      _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum h1.le
      _ = (1 - r)⁻¹ := one_div _
  have hbound : ∀ T : ℕ, 0 < T →
      |(T : ℝ)⁻¹ * (∫ ω, (∑ t ∈ Finset.range T, avgReward mdp (ω t).1 (ω t).2)
          ∂trajectoryLaw mdp π s₀) - J| ≤
        (M * C * (1 - r)⁻¹) / (T : ℝ) := fun T hT ↦ by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hint : ∀ t ∈ Finset.range T,
        Integrable (fun ω : ℕ → S × JointAct Act ↦ avgReward mdp (ω t).1 (ω t).2)
          (trajectoryLaw mdp π s₀) := fun t _ ↦ by
      have hf : Integrable (fun sa : S × JointAct Act ↦ avgReward mdp sa.1 sa.2)
          ((trajectoryLaw mdp π s₀).map (fun ω ↦ ω t)) := Integrable.of_finite
      exact (integrable_map_measure hf.aestronglyMeasurable
        (measurable_pi_apply t).aemeasurable).mp hf
    rw [MeasureTheory.integral_finsetSum _ hint]
    have hrewrite :
        (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ∫ ω, avgReward mdp (ω t).1 (ω t).2
            ∂trajectoryLaw mdp π s₀) - J =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            ((∫ ω, avgReward mdp (ω t).1 (ω t).2 ∂trajectoryLaw mdp π s₀) - J) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
    rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hTpos)]
    calc (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T,
            ((∫ ω, avgReward mdp (ω t).1 (ω t).2 ∂trajectoryLaw mdp π s₀) - J)|
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            |∫ ω, avgReward mdp (ω t).1 (ω t).2 ∂trajectoryLaw mdp π s₀ - J| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hTpos).le
      _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, M * (C * r ^ t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep t) (inv_pos.mpr hTpos).le
      _ = (T : ℝ)⁻¹ * (M * C * ∑ t ∈ Finset.range T, r ^ t) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ (T : ℝ)⁻¹ * (M * C * (1 - r)⁻¹) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hgeom T) (mul_nonneg hM_nn hC_pos.le))
            (inv_pos.mpr hTpos).le
      _ = (M * C * (1 - r)⁻¹) / (T : ℝ) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M * C * (1 - r)⁻¹) / ε)
  refine ⟨max 1 N₀, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N₀) hT)
  have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hN₀le : (N₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 N₀) hT)
  rw [Real.dist_eq]
  calc |(T : ℝ)⁻¹ * (∫ ω, (∑ t ∈ Finset.range T, avgReward mdp (ω t).1 (ω t).2)
          ∂trajectoryLaw mdp π s₀) - J|
      ≤ (M * C * (1 - r)⁻¹) / (T : ℝ) := hbound T hTpos
    _ < ε := by
        rw [div_lt_iff₀ hTposR]
        have h1 : M * C * (1 - r)⁻¹ < ε * (N₀ : ℝ) := by
          have h2 := (div_lt_iff₀ hε).mp hN₀
          linarith
        have h2 : ε * (N₀ : ℝ) ≤ ε * (T : ℝ) := mul_le_mul_of_nonneg_left hN₀le hε.le
        linarith

end TrajectoryMarginals

/-! ### Mixing Time `\tau(\beta) = \mathcal{O}(\log(1/\beta))` (Eq. 6) -/

section MixingTime

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Bound on `\| \Psi - \mathbb{E}[\phi(s_k)(\phi(s_{k+1}) - \phi(s_k))^\top \mid s_0 = s] \|_2`
in terms of the `k`-step `\ell_1` distance to stationarity. -/
theorem matL2Norm_tdMatrix_sub_stepTDMatrix_le (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (d : S → ℝ) (s : S) (k : ℕ) :
    matL2Norm (tdMatrix mdp π φ d - stepTDMatrix mdp π φ s k) ≤
      2 * ∑ u : S, |d u - (stateTransitionMatrix mdp π ^ k) s u| := by
  have hrow : ∀ u : S, ∑ v : S, stateTransitionMatrix mdp π u v = 1 := fun u ↦ by
    have h := congrFun (mem_rowStochastic.mp (stateTransitionMatrix_mem_rowStochastic mdp π)).2 u
    simpa [Matrix.mulVec, dotProduct] using h
  refine matL2Norm_le_of_mulVec _
    (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) fun x ↦ ?_
  have hvec : WithLp.toLp 2 ((tdMatrix mdp π φ d - stepTDMatrix mdp π φ s k) *ᵥ x.ofLp) =
      ∑ u : S, ∑ v : S,
        ((d u - (stateTransitionMatrix mdp π ^ k) s u) *
          stateTransitionMatrix mdp π u v * (⟪φ v - φ u, x⟫)) • φ u := by
    ext j
    have hsum_apply : ∀ (t : Finset S) (g : S → EuclideanSpace ℝ (Fin n)),
        (∑ a ∈ t, g a).ofLp j = ∑ a ∈ t, (g a).ofLp j := fun t g ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, tdMatrix_apply, stepTDMatrix_apply]
    change ∑ j' : Fin n,
        ((∑ u : S, ∑ v : S, d u * stateTransitionMatrix mdp π u v *
            (φ u j * (φ v j' - φ u j'))) -
          ∑ u : S, ∑ v : S, (stateTransitionMatrix mdp π ^ k) s u *
            stateTransitionMatrix mdp π u v * (φ u j * (φ v j' - φ u j'))) * x.ofLp j' =
      (∑ u : S, ∑ v : S,
        ((d u - (stateTransitionMatrix mdp π ^ k) s u) *
          stateTransitionMatrix mdp π u v * (⟪φ v - φ u, x⟫)) • φ u).ofLp j
    have hrhs : ∀ (u v : S), ⟪φ v - φ u, x⟫ = ∑ j' : Fin n, (φ v j' - φ u j') * x.ofLp j' :=
      fun u v ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
    have hrhs_eval :
        (∑ u : S, ∑ v : S,
          ((d u - (stateTransitionMatrix mdp π ^ k) s u) *
            stateTransitionMatrix mdp π u v * (⟪φ v - φ u, x⟫)) • φ u).ofLp j =
          ∑ u : S, ∑ v : S,
            (d u - (stateTransitionMatrix mdp π ^ k) s u) * stateTransitionMatrix mdp π u v *
              (∑ j' : Fin n, (φ v j' - φ u j') * x.ofLp j') * (φ u).ofLp j := by
      rw [hsum_apply Finset.univ]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hsum_apply Finset.univ]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [PiLp.smul_apply, hrhs]
    rw [hrhs_eval]
    trans ∑ u : S, ∑ v : S, ∑ j' : Fin n,
        ((d u - (stateTransitionMatrix mdp π ^ k) s u) * stateTransitionMatrix mdp π u v *
          (φ u j * (φ v j' - φ u j')) * x.ofLp j')
    · simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      ring
  rw [hvec]
  calc ‖∑ u : S, ∑ v : S,
          ((d u - (stateTransitionMatrix mdp π ^ k) s u) *
            stateTransitionMatrix mdp π u v * (⟪φ v - φ u, x⟫)) • φ u‖
      ≤ ∑ u : S, ‖∑ v : S,
          ((d u - (stateTransitionMatrix mdp π ^ k) s u) *
            stateTransitionMatrix mdp π u v * (⟪φ v - φ u, x⟫)) • φ u‖ := norm_sum_le _ _
    _ ≤ ∑ u : S, ∑ v : S,
          ‖((d u - (stateTransitionMatrix mdp π ^ k) s u) *
            stateTransitionMatrix mdp π u v * (⟪φ v - φ u, x⟫)) • φ u‖ :=
        Finset.sum_le_sum fun u _ ↦ norm_sum_le _ _
    _ ≤ ∑ u : S, ∑ v : S,
          |d u - (stateTransitionMatrix mdp π ^ k) s u| *
            stateTransitionMatrix mdp π u v * (2 * ‖x‖) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (stateTransitionMatrix_nonneg mdp π u v)]
        have hcs : |⟪φ v - φ u, x⟫| ≤ 2 * ‖x‖ := by
          calc |⟪φ v - φ u, x⟫| ≤ ‖φ v - φ u‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖φ v‖ + ‖φ u‖) * ‖x‖ :=
                mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
            _ ≤ (1 + 1) * ‖x‖ :=
                mul_le_mul_of_nonneg_right (add_le_add (hφ v) (hφ u)) (norm_nonneg _)
            _ = 2 * ‖x‖ := by ring
        calc |d u - (stateTransitionMatrix mdp π ^ k) s u| *
              stateTransitionMatrix mdp π u v * |⟪φ v - φ u, x⟫| * ‖φ u‖
            ≤ |d u - (stateTransitionMatrix mdp π ^ k) s u| *
              stateTransitionMatrix mdp π u v * (2 * ‖x‖) * 1 := by
              have h1 := mul_nonneg (abs_nonneg (d u - (stateTransitionMatrix mdp π ^ k) s u))
                (stateTransitionMatrix_nonneg mdp π u v)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hcs h1) (hφ u) (norm_nonneg _)
                (mul_nonneg h1 (by positivity))
          _ = |d u - (stateTransitionMatrix mdp π ^ k) s u| *
              stateTransitionMatrix mdp π u v * (2 * ‖x‖) := mul_one _
    _ = (2 * ∑ u : S, |d u - (stateTransitionMatrix mdp π ^ k) s u|) * ‖x‖ := by
        trans ∑ u : S, |d u - (stateTransitionMatrix mdp π ^ k) s u| *
            (∑ v : S, stateTransitionMatrix mdp π u v) * (2 * ‖x‖)
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        · simp_rw [hrow, mul_one, ← Finset.sum_mul]
          ring

/-- **Existence of logarithmic mixing time** (Eq. 6, `eq: mixing time`, L963–968): under
Assumptions 1 and 4, there exists a mixing-time function `\tau : \mathbb{R} \to \mathbb{N}` and a
constant `C_\tau > 0` such that for every `\beta \in (0, 1/2]`, `\tau(\beta) \ge 1`,
`SatisfiesMixingTime mdp π φ d β (τ β)`, the geometric `\ell_1` mixing error at
`k \ge \tau(\beta) - 1` is at most `\beta / 2`, and `\tau(\beta) \le C_\tau \log(1/\beta)`. -/
theorem exists_mixingTime_log_bound [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : ∀ s, ‖φ s‖ ≤ 1) :
    ∃ (τ : ℝ → ℕ) (Cτ : ℝ), 0 < Cτ ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 2),
        1 ≤ τ β ∧ (τ β : ℝ) ≤ Cτ * Real.log (1 / β) ∧
        SatisfiesMixingTime mdp π φ (stationaryDist mdp π hA) β (τ β) ∧
        ∀ (s : S) (k : ℕ), τ β - 1 ≤ k →
          ∑ u : S, |(stateTransitionMatrix mdp π ^ k) s u - stationaryDist mdp π hA u| ≤
            β / 2 := by
  obtain ⟨C, hC_pos, r, ⟨hr_pos, hr_lt1⟩, hmix⟩ := exists_geometric_mixing mdp π hA
  let C' : ℝ := max 1 (2 * C / r)
  have hC'_ge1 : 1 ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := lt_of_lt_of_le one_pos hC'_ge1
  have hlogr_pos : 0 < Real.log (r⁻¹) := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr_pos, hr_lt1⟩)
  let τ : ℝ → ℕ := fun β ↦ max 1 (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) + 1)
  let Cτ : ℝ := (Real.log (C') / Real.log 2 + 1) / Real.log (r⁻¹) + 2 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCτ_pos : 0 < Cτ := by
    have h1 : 0 ≤ Real.log C' := Real.log_nonneg hC'_ge1
    positivity
  refine ⟨τ, Cτ, hCτ_pos, fun β ⟨hβ_pos, hβ_le⟩ ↦ ?_⟩
  have h1_le : 1 ≤ τ β := le_max_left _ _
  have hlog_inv_ge : Real.log 2 ≤ Real.log (1 / β) := by
    apply Real.log_le_log two_pos
    rw [le_div_iff₀ hβ_pos]
    linarith
  have hτ_le : (τ β : ℝ) ≤ Cτ * Real.log (1 / β) := by
    have harg_nn : 0 ≤ Real.log (C' / β) / Real.log (r⁻¹) := by
      apply div_nonneg
      · apply Real.log_nonneg
        rw [one_le_div hβ_pos]
        linarith
      · exact hlogr_pos.le
    have hceil_le : (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) ≤
        Real.log (C' / β) / Real.log (r⁻¹) + 1 :=
      (Nat.ceil_lt_add_one harg_nn).le
    have hlog_split : Real.log (C' / β) = Real.log C' + Real.log (1 / β) := by
      rw [div_eq_mul_inv, Real.log_mul hC'_pos.ne' (inv_ne_zero hβ_pos.ne'), one_div]
    have hlogC'_le : Real.log C' ≤ (Real.log C' / Real.log 2) * Real.log (1 / β) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog_inv_ge (Real.log_nonneg hC'_ge1)
    have hone_le_div : 1 ≤ (1 / Real.log 2) * Real.log (1 / β) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
      exact hlog_inv_ge
    have hRHS : (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) + 1 ≤
        Cτ * Real.log (1 / β) := by
      have hsub1 : Real.log (C' / β) / Real.log (r⁻¹) ≤
          ((Real.log C' / Real.log 2 + 1) / Real.log (r⁻¹)) * Real.log (1 / β) := by
        rw [hlog_split]
        have hnum : Real.log C' + Real.log (1 / β) ≤
            (Real.log C' / Real.log 2 + 1) * Real.log (1 / β) := by
          linarith
        calc (Real.log C' + Real.log (1 / β)) / Real.log (r⁻¹)
            ≤ ((Real.log C' / Real.log 2 + 1) * Real.log (1 / β)) / Real.log (r⁻¹) :=
              div_le_div_of_nonneg_right hnum hlogr_pos.le
          _ = ((Real.log C' / Real.log 2 + 1) / Real.log (r⁻¹)) * Real.log (1 / β) := by ring
      have hsub2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / β) := by
        have hmul := mul_le_mul_of_nonneg_left hone_le_div two_pos.le
        have hrew : 2 * ((1 / Real.log 2) * Real.log (1 / β)) =
            (2 / Real.log 2) * Real.log (1 / β) := by ring
        linarith
      calc (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) + 1
          ≤ Real.log (C' / β) / Real.log (r⁻¹) + 2 := by linarith
        _ ≤ ((Real.log C' / Real.log 2 + 1) / Real.log (r⁻¹)) * Real.log (1 / β) +
            (2 / Real.log 2) * Real.log (1 / β) := add_le_add hsub1 hsub2
        _ = Cτ * Real.log (1 / β) := by simp only [Cτ]; ring
    have hmax_eq : (τ β : ℝ) =
        max (1 : ℝ) ((Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) + 1) := by
      simp [τ, Nat.cast_add]
    rw [hmax_eq]
    refine max_le ?_ hRHS
    have : (1 : ℝ) ≤ (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) := Nat.cast_nonneg _
      linarith
    exact this.trans hRHS
  have hmix_tail : ∀ (s : S) (k : ℕ), τ β - 1 ≤ k →
      ∑ u : S, |(stateTransitionMatrix mdp π ^ k) s u - stationaryDist mdp π hA u| ≤ β / 2 := by
    intro s k hk
    have hceil_le_k : (Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) : ℝ) ≤ (k : ℝ) := by
      have h1 : Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) ≤ τ β - 1 := by
        have h2 : Nat.ceil (Real.log (C' / β) / Real.log (r⁻¹)) + 1 ≤ τ β := le_max_right _ _
        omega
      exact Nat.cast_le.mpr (h1.trans hk)
    have hdiv_le_k : Real.log (C' / β) / Real.log (r⁻¹) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans hceil_le_k
    have hlog_le : Real.log (C' / β) ≤ (k : ℝ) * Real.log (r⁻¹) :=
      (div_le_iff₀ hlogr_pos).mp hdiv_le_k
    have hpow_inv : C' / β ≤ (r⁻¹) ^ k := by
      rw [← Real.exp_log (div_pos hC'_pos hβ_pos), ← Real.rpow_natCast,
        Real.rpow_def_of_pos (inv_pos.mpr hr_pos)]
      rw [mul_comm]
      exact Real.exp_le_exp.mpr hlog_le
    have hrk_le : r ^ k ≤ β / C' := by
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      have h1 : C' * r ^ k ≤ β := by
        have hinv : (r⁻¹) ^ k = (r ^ k)⁻¹ := inv_pow r k
        rw [hinv, div_le_iff₀ hβ_pos] at hpow_inv
        have h2 := mul_le_mul_of_nonneg_right hpow_inv hrk_pos.le
        have h3 : (r ^ k)⁻¹ * β * r ^ k = β := by field_simp [hrk_pos.ne']
        linarith
      exact (le_div_iff₀ hC'_pos).mpr (by linarith)
    have hC_le : C ≤ C' / 2 := by
      have h1 : 2 * C / r ≤ C' := le_max_right _ _
      have h2 : 2 * C ≤ 2 * C / r := by
        rw [le_div_iff₀ hr_pos]
        nlinarith
      linarith
    calc ∑ u : S, |(stateTransitionMatrix mdp π ^ k) s u - stationaryDist mdp π hA u|
        ≤ C * r ^ k := hmix k s
      _ ≤ (C' / 2) * (β / C') :=
          mul_le_mul hC_le hrk_le (pow_nonneg hr_pos.le k) (by positivity)
      _ = β / 2 := by field_simp [hC'_pos.ne']
  refine ⟨h1_le, hτ_le, ?_, hmix_tail⟩
  rw [satisfiesMixingTime_iff]
  intro s k hk
  have hk' : τ β - 1 ≤ k := (Nat.sub_le (τ β) 1).trans hk
  calc matL2Norm (tdMatrix mdp π φ (stationaryDist mdp π hA) - stepTDMatrix mdp π φ s k)
      ≤ 2 * ∑ u : S, |stationaryDist mdp π hA u - (stateTransitionMatrix mdp π ^ k) s u| :=
        matL2Norm_tdMatrix_sub_stepTDMatrix_le mdp π φ hφ _ s k
    _ = 2 * ∑ u : S, |(stateTransitionMatrix mdp π ^ k) s u - stationaryDist mdp π hA u| := by
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ abs_sub_comm _ _
    _ ≤ 2 * (β / 2) := mul_le_mul_of_nonneg_left (hmix_tail s k hk') two_pos.le
    _ = β := by ring

end MixingTime

/-! ### Negative Definiteness of `\Psi`, Invertibility, and Lyapunov Matrix for `\tilde{\Psi}` -/

section LyapunovStability

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Under Assumption 4 (`IsValidFeatureMap`), the feature dimension `n` is strictly smaller than
`|\mathcal{S}|`. -/
theorem card_lt_of_isValidFeatureMap (φ : S → EuclideanSpace ℝ (Fin n))
    (hφ : IsValidFeatureMap φ) : n < Fintype.card S := by
  obtain ⟨-, hinj0, hno1⟩ := (isValidFeatureMap_iff φ).mp hφ
  have hinj : Function.Injective (Matrix.mulVecLin (featureMatrix φ)) := hinj0
  have hle : n ≤ Fintype.card S := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using h
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfin : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (S → ℝ) := by
    simp [heq]
  have hsurj : Function.Surjective (Matrix.mulVecLin (featureMatrix φ)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨u, hu⟩ := hsurj (fun _ ↦ (1 : ℝ))
  exact hno1 u hu

/-- Exact Dirichlet-form identity for the quadratic form of `\Psi` (Tsitsiklis–Van Roy 1999):
`w^\top \Psi w = -\frac{1}{2} \sum_{s, s'} d(s) P^\pi(s, s') ((\Phi w)(s') - (\Phi w)(s))^2`. -/
theorem dotProduct_tdMatrix_eq [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (w : Fin n → ℝ) :
    w ⬝ᵥ (tdMatrix mdp π φ (stationaryDist mdp π hA) *ᵥ w) =
      -(1 / 2 : ℝ) * ∑ s : S, ∑ s' : S,
        stationaryDist mdp π hA s * stateTransitionMatrix mdp π s s' *
          ((featureMatrix φ *ᵥ w) s' - (featureMatrix φ *ᵥ w) s) ^ 2 := by
  classical
  let d := stationaryDist mdp π hA
  let P := stateTransitionMatrix mdp π
  let v : S → ℝ := featureMatrix φ *ᵥ w
  have hrow : ∀ s : S, ∑ s' : S, P s s' = 1 := fun s ↦ by
    have h := congrFun (mem_rowStochastic.mp (stateTransitionMatrix_mem_rowStochastic mdp π)).2 s
    simpa [Matrix.mulVec, dotProduct] using h
  have hcol : ∀ s' : S, ∑ s : S, d s * P s s' = d s' := fun s' ↦ by
    have h := congrFun (stationaryDist_vecMul mdp π hA) s'
    simpa [vecMul, dotProduct] using h
  have hlhs : w ⬝ᵥ (tdMatrix mdp π φ d *ᵥ w) =
      ∑ s : S, ∑ s' : S, d s * P s s' * (v s * (v s' - v s)) := by
    have hv : ∀ s : S, v s = ∑ j : Fin n, φ s j * w j := fun s ↦ by
      simp [v, Matrix.mulVec, dotProduct, featureMatrix_apply]
    have h1 : ∀ s s' : S,
        d s * P s s' * (v s * (v s' - v s)) =
          ∑ j : Fin n, ∑ k : Fin n,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k) := fun s s' ↦ by
      rw [hv s, hv s', ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [h1]
    have hstep1 :
        w ⬝ᵥ (tdMatrix mdp π φ d *ᵥ w) =
          ∑ j : Fin n, ∑ k : Fin n, ∑ s : S, ∑ s' : S,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k) := by
      simp only [dotProduct, Matrix.mulVec, tdMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hstep1]
    calc ∑ j : Fin n, ∑ k : Fin n, ∑ s : S, ∑ s' : S,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k)
        = ∑ j : Fin n, ∑ s : S, ∑ k : Fin n, ∑ s' : S,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ s : S, ∑ j : Fin n, ∑ k : Fin n, ∑ s' : S,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k) := Finset.sum_comm
      _ = ∑ s : S, ∑ j : Fin n, ∑ s' : S, ∑ k : Fin n,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k) := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ s : S, ∑ s' : S, ∑ j : Fin n, ∑ k : Fin n,
            w j * (d s * P s s' * (φ s j * (φ s' k - φ s k)) * w k) := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  have hsq : ∑ s : S, ∑ s' : S, d s * P s s' * (v s' - v s) ^ 2 =
      -2 * ∑ s : S, ∑ s' : S, d s * P s s' * (v s * (v s' - v s)) := by
    have hsum1 : ∑ s : S, ∑ s' : S, d s * P s s' * v s' ^ 2 = ∑ s' : S, d s' * v s' ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← Finset.sum_mul, hcol s']
    have hsum2 : ∑ s : S, ∑ s' : S, d s * P s s' * v s ^ 2 = ∑ s : S, d s * v s ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      trans d s * (∑ s' : S, P s s') * v s ^ 2
      · rw [Finset.mul_sum, Finset.sum_mul]
      · rw [hrow s, mul_one]
    have hexp1 : ∑ s : S, ∑ s' : S, d s * P s s' * (v s' - v s) ^ 2 =
        (∑ s : S, ∑ s' : S, d s * P s s' * v s' ^ 2) -
          2 * (∑ s : S, ∑ s' : S, d s * P s s' * (v s * v s')) +
          (∑ s : S, ∑ s' : S, d s * P s s' * v s ^ 2) := by
      have hinner : ∀ s : S,
          ∑ s' : S, d s * P s s' * (v s' - v s) ^ 2 =
            (∑ s' : S, d s * P s s' * v s' ^ 2) -
              2 * (∑ s' : S, d s * P s s' * (v s * v s')) +
              (∑ s' : S, d s * P s s' * v s ^ 2) := fun s ↦ by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hexp2 : ∑ s : S, ∑ s' : S, d s * P s s' * (v s * (v s' - v s)) =
        (∑ s : S, ∑ s' : S, d s * P s s' * (v s * v s')) -
          (∑ s : S, ∑ s' : S, d s * P s s' * v s ^ 2) := by
      have hinner : ∀ s : S,
          ∑ s' : S, d s * P s s' * (v s * (v s' - v s)) =
            (∑ s' : S, d s * P s s' * (v s * v s')) -
              (∑ s' : S, d s * P s s' * v s ^ 2) := fun s ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        ring
      simp_rw [hinner, Finset.sum_sub_distrib]
    rw [hexp1, hexp2, hsum1, hsum2]
    ring
  rw [hlhs, hsq]
  ring

/-- **Negative definiteness of `\Psi`** (Section 5, L962; Appendix A, L1477): under Assumptions 1
and 4, `w^\top \Psi w < 0` for every nonzero `w \in \mathbb{R}^n`. -/
theorem dotProduct_tdMatrix_neg [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : IsValidFeatureMap φ)
    {w : Fin n → ℝ} (hw : w ≠ 0) :
    w ⬝ᵥ (tdMatrix mdp π φ (stationaryDist mdp π hA) *ᵥ w) < 0 := by
  classical
  obtain ⟨-, hinj, hno1⟩ := (isValidFeatureMap_iff φ).mp hφ
  rw [dotProduct_tdMatrix_eq]
  have hsum_pos : 0 < ∑ s : S, ∑ s' : S,
      stationaryDist mdp π hA s * stateTransitionMatrix mdp π s s' *
        ((featureMatrix φ *ᵥ w) s' - (featureMatrix φ *ᵥ w) s) ^ 2 := by
    have hnn : ∀ s s' : S, 0 ≤ stationaryDist mdp π hA s * stateTransitionMatrix mdp π s s' *
        ((featureMatrix φ *ᵥ w) s' - (featureMatrix φ *ᵥ w) s) ^ 2 := fun s s' ↦
      mul_nonneg (mul_nonneg (stationaryDist_nonneg mdp π hA s)
        (stateTransitionMatrix_nonneg mdp π s s')) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ s : S, ∑ s' : S,
        stationaryDist mdp π hA s * stateTransitionMatrix mdp π s s' *
          ((featureMatrix φ *ᵥ w) s' - (featureMatrix φ *ᵥ w) s) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ hnn s s'
    refine lt_of_le_of_ne hsum_nn fun hzero ↦ ?_
    have hzero' := hzero.symm
    have hedge : ∀ s s' : S, 0 < stateTransitionMatrix mdp π s s' →
        (featureMatrix φ *ᵥ w) s' = (featureMatrix φ *ᵥ w) s := by
      intro s s' hpos
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hnn a b)).mp hzero' s (Finset.mem_univ s)
      have hs'0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hnn s b)).mp hs0 s'
        (Finset.mem_univ s')
      have hdpos : 0 < stationaryDist mdp π hA s := stationaryDist_pos mdp π hA s
      have hsq0 : ((featureMatrix φ *ᵥ w) s' - (featureMatrix φ *ᵥ w) s) ^ 2 = 0 :=
        (mul_eq_zero.mp hs'0).resolve_left (mul_pos hdpos hpos).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hpath : ∀ (k : ℕ) (s s' : S), 0 < (stateTransitionMatrix mdp π ^ k) s s' →
        (featureMatrix φ *ᵥ w) s' = (featureMatrix φ *ᵥ w) s := by
      intro k
      induction k with
      | zero =>
        intro s s' hpos
        rw [pow_zero, Matrix.one_apply] at hpos
        by_cases hss' : s = s'
        · rw [hss']
        · simp [hss'] at hpos
      | succ k ih =>
        intro s s' hpos
        rw [pow_succ, Matrix.mul_apply] at hpos
        have hex : ∃ u : S, 0 < (stateTransitionMatrix mdp π ^ k) s u *
            stateTransitionMatrix mdp π u s' := by
          by_contra hall
          push Not at hall
          have hle : ∑ u : S, (stateTransitionMatrix mdp π ^ k) s u *
              stateTransitionMatrix mdp π u s' ≤ 0 :=
            Finset.sum_nonpos fun u _ ↦ hall u
          linarith
        obtain ⟨u, hu⟩ := hex
        have hu1 : 0 < (stateTransitionMatrix mdp π ^ k) s u := by
          have hnn1 : 0 ≤ (stateTransitionMatrix mdp π ^ k) s u :=
            Matrix.pow_apply_nonneg (stateTransitionMatrix_nonneg mdp π) k s u
          rcases lt_or_eq_of_le hnn1 with hlt | heq
          · exact hlt
          · rw [← heq, zero_mul] at hu
            exact absurd hu (lt_irrefl 0)
        have hu2 : 0 < stateTransitionMatrix mdp π u s' := by
          have hnn2 : 0 ≤ stateTransitionMatrix mdp π u s' :=
            stateTransitionMatrix_nonneg mdp π u s'
          rcases lt_or_eq_of_le hnn2 with hlt | heq
          · exact hlt
          · rw [← heq, mul_zero] at hu
            exact absurd hu (lt_irrefl 0)
        exact (hedge u s' hu2).trans (ih s u hu1)
    obtain ⟨-, m, -, hm⟩ := stateTransitionMatrix_isPrimitive mdp π hA
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hconst : ∀ s : S, (featureMatrix φ *ᵥ w) s = (featureMatrix φ *ᵥ w) s₀ := fun s ↦
      hpath m s₀ s (hm s₀ s)
    let c : ℝ := (featureMatrix φ *ᵥ w) s₀
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hv0 : featureMatrix φ *ᵥ w = featureMatrix φ *ᵥ 0 := by
        ext s
        rw [hconst s, mulVec_zero]
        exact hc0
      exact hw (hinj hv0)
    have h1 : featureMatrix φ *ᵥ (c⁻¹ • w) = fun _ ↦ (1 : ℝ) := by
      ext s
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, hconst s]
      exact inv_mul_cancel₀ hc_ne
    exact hno1 (c⁻¹ • w) h1
  linarith

/-- `\Psi` is invertible (`IsUnit`) under Assumptions 1 and 4 (Section 5, L962). -/
theorem isUnit_tdMatrix [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : IsValidFeatureMap φ) :
    IsUnit (tdMatrix mdp π φ (stationaryDist mdp π hA)) := by
  let Ψ := tdMatrix mdp π φ (stationaryDist mdp π hA)
  have hinj : Function.Injective Ψ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hne
    have hneg := dotProduct_tdMatrix_neg mdp π φ hA hφ hne
    have h0 : w ⬝ᵥ (Ψ *ᵥ w) = 0 := by
      change w ⬝ᵥ Ψ.mulVecLin w = 0
      rw [hw, dotProduct_zero]
    linarith
  have hbij : Function.Bijective Ψ.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective Ψ.mulVecLin hbij
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hΨB : Ψ * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, B, Matrix.toLin'_toMatrix',
      LinearEquiv.coe_toLinearMap]
    exact e.apply_symm_apply v
  have hBΨ : B * Ψ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, B, Matrix.toLin'_toMatrix',
      LinearEquiv.coe_toLinearMap]
    exact e.symm_apply_apply v
  exact ⟨⟨Ψ, B, hΨB, hBΨ⟩, rfl⟩

/-- Fixed-point equation `\Psi w^* = -b` (Eq. 6 / `eq: ode`). -/
theorem tdMatrix_mulVec_tdFixedPoint [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : IsValidFeatureMap φ) :
    tdMatrix mdp π φ (stationaryDist mdp π hA) *ᵥ
      (tdFixedPoint mdp π φ (stationaryDist mdp π hA)).ofLp =
      -tdVector mdp π φ (stationaryDist mdp π hA) := by
  let d := stationaryDist mdp π hA
  let Ψ := tdMatrix mdp π φ d
  have hu : IsUnit Ψ := isUnit_tdMatrix mdp π φ hA hφ
  rw [tdFixedPoint_ofLp, mulVec_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv Ψ ((Matrix.isUnit_iff_isUnit_det Ψ).mp hu), one_mulVec]

/-- Strict spectral gap for the negative-definite matrix `\Psi`: there exists `\alpha_\Psi > 0`
such that `w^\top \Psi w \le -\alpha_\Psi \|w\|_2^2` for all `w \in \mathbb{R}^n`. -/
theorem exists_tdMatrix_quadratic_gap [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : IsValidFeatureMap φ) :
    ∃ α > 0, ∀ w : Fin n → ℝ,
      w ⬝ᵥ (tdMatrix mdp π φ (stationaryDist mdp π hA) *ᵥ w) ≤ -α * (w ⬝ᵥ w) := by
  let d := stationaryDist mdp π hA
  let Ψ := tdMatrix mdp π φ d
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun w ↦ ?_⟩
    simp [dotProduct]
  | succ m =>
    let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun u ↦ -(u.ofLp ⬝ᵥ (Ψ *ᵥ u.ofLp))
    have hf_cont : Continuous f := by
      have hcoord : ∀ j : Fin (m + 1), Continuous (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
          u.ofLp j) := fun j ↦ PiLp.continuous_apply 2 _ j
      have hquad : Continuous (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∑ i : Fin (m + 1), u.ofLp i * ∑ j : Fin (m + 1), Ψ i j * u.ofLp j) := by
        fun_prop
      simpa [f, dotProduct, Matrix.mulVec] using hquad.neg
    have hs_compact : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      isCompact_sphere 0 1
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).Nonempty := by
      refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
      simp
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hs_compact.exists_isMinOn hs_ne hf_cont.continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have hnorm1 : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
      have hu₀0 : u₀ = 0 := by ext i; exact congrFun h0 i
      simp [hu₀0] at hnorm1
    have hα_pos : 0 < f u₀ := by
      have hneg := dotProduct_tdMatrix_neg mdp π φ hA hφ hu₀_ne
      change 0 < -(u₀.ofLp ⬝ᵥ (Ψ *ᵥ u₀.ofLp))
      linarith
    refine ⟨f u₀, hα_pos, fun w ↦ ?_⟩
    by_cases hw : w = 0
    · subst hw
      simp [dotProduct]
    · let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 w
      have hv_pos : 0 < ‖v‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ hw ?_
        ext i
        exact congrFun (congrArg WithLp.ofLp h0) i
      let u : EuclideanSpace ℝ (Fin (m + 1)) := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hmin : f u₀ ≤ f u := hu₀_min hu_mem
      have hu_ofLp : u.ofLp = ‖v‖⁻¹ • w := rfl
      have hfu : f u = ‖v‖⁻¹ ^ 2 * -(w ⬝ᵥ (Ψ *ᵥ w)) := by
        change -(u.ofLp ⬝ᵥ (Ψ *ᵥ u.ofLp)) = _
        rw [hu_ofLp, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hww : w ⬝ᵥ w = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, v, Real.norm_eq_abs, sq]
      rw [hfu] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
      have hsimp : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * -(w ⬝ᵥ (Ψ *ᵥ w))) = -(w ⬝ᵥ (Ψ *ᵥ w)) := by
        field_simp [hv_pos.ne']
      rw [hsimp, ← hww] at hmul
      linarith

/-- Explicit positive-definite diagonal Lyapunov matrix `P = \mathrm{diag}(\gamma, 1, \dots, 1)`
for the augmented ODE matrix `\tilde{\Psi}` (Appendix A.2), giving strict Lyapunov contraction
`\theta^\top (P \tilde{\Psi} + \tilde{\Psi}^\top P) \theta \le -\alpha \|\theta\|_2^2`. -/
theorem exists_posDef_lyapunov_matrix [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : IsValidFeatureMap φ) :
    ∃ (γ α : ℝ), 0 < γ ∧ 0 < α ∧
      let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.diagonal (Fin.cons γ fun _ ↦ (1 : ℝ))
      P.PosDef ∧
      ∀ θ : Fin (n + 1) → ℝ,
        θ ⬝ᵥ ((P * augmentedMatrix mdp π φ (stationaryDist mdp π hA) +
          (augmentedMatrix mdp π φ (stationaryDist mdp π hA))ᵀ * P) *ᵥ θ) ≤
          -α * (θ ⬝ᵥ θ) := by
  let d := stationaryDist mdp π hA
  let Ψ := tdMatrix mdp π φ d
  let Ψt := augmentedMatrix mdp π φ d
  obtain ⟨α₀, hα₀_pos, hgap⟩ := exists_tdMatrix_quadratic_gap mdp π φ hA hφ
  let v : Fin n → ℝ := fun j ↦ ∑ s : S, d s * φ s j
  let vSq : ℝ := v ⬝ᵥ v
  have hvSq_nn : 0 ≤ vSq := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
  let γ : ℝ := α₀ / 2 + vSq / α₀
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, α₀, hγ_pos, hα₀_pos, ?_, ?_⟩
  · rw [Matrix.posDef_diagonal_iff]
    intro i
    refine Fin.cases hγ_pos (fun _ ↦ one_pos) i
  · intro θ
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (Fin.cons γ fun _ ↦ (1 : ℝ))
    let μ : ℝ := θ 0
    let w : Fin n → ℝ := fun j ↦ θ j.succ
    have hT : θ ⬝ᵥ ((Ψtᵀ * P) *ᵥ θ) = θ ⬝ᵥ ((P * Ψt) *ᵥ θ) := by
      have hP_sym : Pᵀ = P := Matrix.diagonal_transpose _
      have hmul : (Ψtᵀ * P)ᵀ = P * Ψt := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP_sym]
      calc θ ⬝ᵥ ((Ψtᵀ * P) *ᵥ θ)
          = (θ ᵥ* (Ψtᵀ * P)) ⬝ᵥ θ := dotProduct_mulVec _ _ _
        _ = ((Ψtᵀ * P)ᵀ *ᵥ θ) ⬝ᵥ θ := by rw [← mulVec_transpose]
        _ = ((P * Ψt) *ᵥ θ) ⬝ᵥ θ := by rw [hmul]
        _ = θ ⬝ᵥ ((P * Ψt) *ᵥ θ) := dotProduct_comm _ _
    have hPΨ : θ ⬝ᵥ ((P * Ψt) *ᵥ θ) = -γ * μ ^ 2 - μ * (w ⬝ᵥ v) + w ⬝ᵥ (Ψ *ᵥ w) := by
      have hPθ : P *ᵥ θ = fun i ↦ Fin.cons (α := fun _ ↦ ℝ) γ (fun _ ↦ (1 : ℝ)) i * θ i := by
        ext i; simp [P, mulVec_diagonal]
      have hstep : θ ⬝ᵥ ((P * Ψt) *ᵥ θ) = (P *ᵥ θ) ⬝ᵥ (Ψt *ᵥ θ) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, Matrix.diagonal_transpose]
      rw [hstep, hPθ, dotProduct, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
      have h0 : (Ψt *ᵥ θ) 0 = -μ := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp [Ψt, μ]
      have hsucc : ∀ j : Fin n, (Ψt *ᵥ θ) j.succ = -v j * μ + (Ψ *ᵥ w) j := fun j ↦ by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp [Ψt, v, Ψ, μ, w, Matrix.mulVec, dotProduct]
      rw [h0]
      simp_rw [hsucc, mul_add, Finset.sum_add_distrib]
      have hlin : ∑ j : Fin n, w j * (-v j * μ) = -(μ * (w ⬝ᵥ v)) := by
        simp only [dotProduct, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hquad : ∑ j : Fin n, w j * (Ψ *ᵥ w) j = w ⬝ᵥ (Ψ *ᵥ w) := rfl
      change γ * μ * -μ + ((∑ j : Fin n, w j * (-v j * μ)) + ∑ j : Fin n, w j * (Ψ *ᵥ w) j) =
        -γ * μ ^ 2 - μ * (w ⬝ᵥ v) + w ⬝ᵥ (Ψ *ᵥ w)
      rw [hlin, hquad]
      ring
    have hcs : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * vSq := by
      simpa [dotProduct, vSq, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
    have hcross : 2 * (-μ * (w ⬝ᵥ v)) ≤ α₀ * (w ⬝ᵥ w) + (vSq / α₀) * μ ^ 2 := by
      have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j)
      have h1 : 0 ≤ (Real.sqrt α₀ * Real.sqrt (w ⬝ᵥ w) -
          (Real.sqrt vSq / Real.sqrt α₀) * |μ|) ^ 2 := sq_nonneg _
      have h2 : |w ⬝ᵥ v| ≤ Real.sqrt (w ⬝ᵥ w) * Real.sqrt vSq := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hww_nn]
        exact Real.sqrt_le_sqrt hcs
      have h3 : -μ * (w ⬝ᵥ v) ≤ |μ| * (Real.sqrt (w ⬝ᵥ w) * Real.sqrt vSq) := by
        calc -μ * (w ⬝ᵥ v) ≤ |-μ * (w ⬝ᵥ v)| := le_abs_self _
          _ = |μ| * |w ⬝ᵥ v| := by rw [abs_mul, abs_neg]
          _ ≤ |μ| * (Real.sqrt (w ⬝ᵥ w) * Real.sqrt vSq) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : 2 * (|μ| * (Real.sqrt (w ⬝ᵥ w) * Real.sqrt vSq)) ≤
          α₀ * (w ⬝ᵥ w) + (vSq / α₀) * μ ^ 2 := by
        have hsq1 : (Real.sqrt α₀ * Real.sqrt (w ⬝ᵥ w)) ^ 2 = α₀ * (w ⬝ᵥ w) := by
          rw [mul_pow, Real.sq_sqrt hα₀_pos.le, Real.sq_sqrt hww_nn]
        have hsq2 : ((Real.sqrt vSq / Real.sqrt α₀) * |μ|) ^ 2 = (vSq / α₀) * μ ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hvSq_nn, Real.sq_sqrt hα₀_pos.le, sq_abs]
        have hprod : (Real.sqrt α₀ * Real.sqrt (w ⬝ᵥ w)) *
            ((Real.sqrt vSq / Real.sqrt α₀) * |μ|) =
            |μ| * (Real.sqrt (w ⬝ᵥ w) * Real.sqrt vSq) := by
          have hne : Real.sqrt α₀ ≠ 0 := (Real.sqrt_pos.mpr hα₀_pos).ne'
          field_simp [hne]
        nlinarith [h1, hsq1, hsq2, hprod]
      linarith
    have hθsq : θ ⬝ᵥ θ = μ ^ 2 + w ⬝ᵥ w := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp [μ, w, dotProduct, sq]
    rw [add_mulVec, dotProduct_add, hT, hPΨ, hθsq]
    have hg : w ⬝ᵥ (Ψ *ᵥ w) ≤ -α₀ * (w ⬝ᵥ w) := hgap w
    have hvmu : 0 ≤ vSq / α₀ * μ ^ 2 := by positivity
    simp only [γ]
    linarith

/-- **Hurwitz stability of `\tilde{\Psi}`** (Appendix A, Condition 3 L1477; Section A.2 L1507):
every complex eigenvalue of `augmentedMatrix` has strictly negative real part. -/
theorem augmentedMatrix_hurwitz [Nonempty S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (hA : IsIrreducibleAperiodic mdp π) (hφ : IsValidFeatureMap φ)
    {μ : ℂ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0)
    (heig : (augmentedMatrix mdp π φ (stationaryDist mdp π hA)).map Complex.ofReal *ᵥ z = μ • z) :
    μ.re < 0 := by
  obtain ⟨γ, α, hγ_pos, hα_pos, _, hlyap⟩ := exists_posDef_lyapunov_matrix mdp π φ hA hφ
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.cons γ fun _ ↦ (1 : ℝ))
  let x : Fin (n + 1) → ℝ := fun i ↦ (z i).re
  let y : Fin (n + 1) → ℝ := fun i ↦ (z i).im
  have hxy_pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    have hi₀_pos : 0 < x i₀ ^ 2 + y i₀ ^ 2 := by
      rcases ne_or_eq (x i₀) 0 with hx | hx
      · positivity
      · have hy : y i₀ ≠ 0 := fun hy ↦ hi₀ (Complex.ext hx hy)
        positivity
    have hsum_nn : ∀ i : Fin (n + 1), 0 ≤ x i ^ 2 + y i ^ 2 := fun i ↦ by positivity
    have hle : x i₀ ^ 2 + y i₀ ^ 2 ≤ ∑ i : Fin (n + 1), (x i ^ 2 + y i ^ 2) :=
      Finset.single_le_sum (fun i _ ↦ hsum_nn i) (Finset.mem_univ i₀)
    have heq : x ⬝ᵥ x + y ⬝ᵥ y = ∑ i : Fin (n + 1), (x i ^ 2 + y i ^ 2) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, sq]
    linarith
  have hPx_pos : 0 < x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y) := by
    let c : ℝ := min γ 1
    have hc_pos : 0 < c := lt_min hγ_pos one_pos
    have hP_lb : ∀ u : Fin (n + 1) → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (P *ᵥ u) := fun u ↦ by
      simp only [P, dotProduct, mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hci : c ≤ Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i := by
        refine Fin.cases (min_le_left γ 1) (fun _ ↦ min_le_right γ 1) i
      nlinarith [mul_self_nonneg (u i)]
    have h1 := hP_lb x
    have h2 := hP_lb y
    nlinarith
  let Ψt := augmentedMatrix mdp π φ (stationaryDist mdp π hA)
  have hre : Ψt *ᵥ x = μ.re • x - μ.im • y := by
    ext i
    have hi := congrArg Complex.re (congrFun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.sub_apply] at hi ⊢
    exact hi
  have him : Ψt *ᵥ y = μ.im • x + μ.re • y := by
    ext i
    have hi := congrArg Complex.im (congrFun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.add_apply] at hi ⊢
    change ∑ j : Fin (n + 1), Ψt i j * y j = μ.im * x i + μ.re * y i
    linarith
  have hsym : ∀ u : Fin (n + 1) → ℝ,
      u ⬝ᵥ ((P * Ψt + Ψtᵀ * P) *ᵥ u) = 2 * (u ⬝ᵥ (P *ᵥ (Ψt *ᵥ u))) := fun u ↦ by
    have hP_sym : Pᵀ = P := Matrix.diagonal_transpose _
    have hmul : (Ψtᵀ * P)ᵀ = P * Ψt := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP_sym]
    have hT : u ⬝ᵥ ((Ψtᵀ * P) *ᵥ u) = u ⬝ᵥ ((P * Ψt) *ᵥ u) := by
      calc u ⬝ᵥ ((Ψtᵀ * P) *ᵥ u)
          = (u ᵥ* (Ψtᵀ * P)) ⬝ᵥ u := dotProduct_mulVec _ _ _
        _ = ((Ψtᵀ * P)ᵀ *ᵥ u) ⬝ᵥ u := by rw [← mulVec_transpose]
        _ = ((P * Ψt) *ᵥ u) ⬝ᵥ u := by rw [hmul]
        _ = u ⬝ᵥ ((P * Ψt) *ᵥ u) := dotProduct_comm _ _
    rw [add_mulVec, dotProduct_add, hT, mulVec_mulVec]
    ring
  have hP_cross : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
    calc x ⬝ᵥ (P *ᵥ y) = (x ᵥ* P) ⬝ᵥ y := dotProduct_mulVec _ _ _
      _ = (Pᵀ *ᵥ x) ⬝ᵥ y := by rw [← mulVec_transpose]
      _ = (P *ᵥ x) ⬝ᵥ y := by rw [Matrix.diagonal_transpose]
      _ = y ⬝ᵥ (P *ᵥ x) := dotProduct_comm _ _
  have hsum_lyap :
      x ⬝ᵥ ((P * Ψt + Ψtᵀ * P) *ᵥ x) + y ⬝ᵥ ((P * Ψt + Ψtᵀ * P) *ᵥ y) =
        2 * μ.re * (x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y)) := by
    rw [hsym x, hsym y, hre, him]
    simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    rw [hP_cross]
    ring
  have hbound : x ⬝ᵥ ((P * Ψt + Ψtᵀ * P) *ᵥ x) + y ⬝ᵥ ((P * Ψt + Ψtᵀ * P) *ᵥ y) ≤
      -α * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    have h1 := hlyap x
    have h2 := hlyap y
    linarith
  rw [hsum_lyap] at hbound
  have hneg : 2 * μ.re * (x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y)) < 0 := by nlinarith
  nlinarith

end LyapunovStability

end Papers.arxiv_2403_15935

end
end
