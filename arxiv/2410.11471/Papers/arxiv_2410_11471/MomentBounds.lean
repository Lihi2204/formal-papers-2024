module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PureJumpProcess.JumpSemigroup
public import PaperLib.Probability.PureJumpProcess.LyapunovMoment
public import Papers.arxiv_2410_11471.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# SRN Polynomial Lyapunov Bounds, Finite Truncation, and Lemma A.1

Polynomial population Lyapunov bounds, almost-sure non-explosion, uniform moment bounds, Dynkin's
formula, finite-state sublevel truncation with matrix-exponential semigroup representation, and
Lemma A.1 for stochastic reaction networks (`arXiv:2410.11471v1`,
`main.tex`, Section 2 and Appendix) under standard Lean axioms:

1. **Polynomial population Lyapunov functions (`popLyapunov`)**:
   finite sublevel sets (`finite_sublevel_popLyapunov`), polynomial-growth bridge
   (`hasPolyGrowth_le_mul_popLyapunov`), and quadratic domination (`sq_le_mul_popLyapunov`).
2. **Lyapunov drift bounds**:
   uniform drift under `SatisfiesPropensityDynkinOn` (`srnGenerator_popLyapunov_le_of_dynkinOn`)
   and pointwise drift under `SatisfiesPropensityDynkinAt`
   (`srnGenerator_popLyapunov_le_of_dynkinAt`).
3. **Non-explosion, moment bounds, and Dynkin's formula**:
   almost-sure finiteness of jump counts (`ae_jumpCountAt_lt_top_of_dynkinOn`) and divergence of
   jump times (`ae_tendsto_jumpTime_nhds_top_of_dynkinOn`), uniform polynomial moment bounds
   (`integrable_popLyapunov_jumpProcess_of_dynkinOn`,
   `integral_popLyapunov_jumpProcess_le_of_dynkinOn`, `integrable_jumpProcess_of_polyGrowth`,
   `abs_expectedOutput_le_of_polyGrowth`), and Dynkin's integral identity (`srn_dynkin_formula`).
4. **Finite-state sublevel truncation**:
   `stoppedDomain`, `stoppedDomainPlus`, `stoppedSrnPropensity`, `stoppedExpectedOutput`, uniform
   $O(B^{-1/2})$ truncation error (`abs_expectedOutput_sub_stopped_le`), finite-subtype matrix
   exponential identity (`stoppedExpectedOutput_eq_exp_smul_mulVec`), and $C^3$ regularity of
   restricted rates (`contDiffOn_stoppedSrnRateSub`).
5. **Lemma A.1 and piecewise-constant jump-interval decomposition**:
   `srn_condExp_intervalIntegral_jumpInterval`, `srn_setIntegral_intervalIntegral_jumpInterval`,
   and `integral_jumpProcess_interval_eq_tsum`.

## Main declarations

* `Papers.arxiv_2410_11471.popLyapunov`
* `Papers.arxiv_2410_11471.finite_sublevel_popLyapunov`
* `Papers.arxiv_2410_11471.hasPolyGrowth_le_mul_popLyapunov`
* `Papers.arxiv_2410_11471.ReactionNetwork.srnGenerator_popLyapunov_le_of_dynkinOn`
* `Papers.arxiv_2410_11471.ReactionNetwork.srnGenerator_popLyapunov_le_of_dynkinAt`
* `Papers.arxiv_2410_11471.ReactionNetwork.ae_jumpCountAt_lt_top_of_dynkinOn`
* `Papers.arxiv_2410_11471.ReactionNetwork.abs_expectedOutput_le_of_polyGrowth`
* `Papers.arxiv_2410_11471.ReactionNetwork.srn_dynkin_formula`
* `Papers.arxiv_2410_11471.ReactionNetwork.abs_expectedOutput_sub_stopped_le`
* `Papers.arxiv_2410_11471.ReactionNetwork.stoppedExpectedOutput_eq_exp_smul_mulVec`
* `Papers.arxiv_2410_11471.ReactionNetwork.contDiffOn_stoppedSrnRateSub`
* `Papers.arxiv_2410_11471.ReactionNetwork.srn_condExp_intervalIntegral_jumpInterval`
* `Papers.arxiv_2410_11471.ReactionNetwork.srn_setIntegral_intervalIntegral_jumpInterval`
* `Papers.arxiv_2410_11471.integral_jumpProcess_interval_eq_tsum`

## Source correspondence

* `main.tex`:
  * Section 2, Assumption 2.1 (`main.tex:206-225`): Lyapunov drift,
    non-explosion, moment bounds, Dynkin's formula, and finite-state truncation.
  * Appendix, Lemma A.1, Eq. (46) (`main.tex:1026-1064`):
    `ReactionNetwork.srn_condExp_intervalIntegral_jumpInterval`,
    `ReactionNetwork.srn_setIntegral_intervalIntegral_jumpInterval`, and
    `integral_jumpProcess_interval_eq_tsum`.

## Source notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Polynomial Population Lyapunov Functions -/

section PopLyapunov

/-- Polynomial population Lyapunov function $V_m(x) = (1 + \lvert x \rvert)^m$ on $\mathbb{N}^N$.
-/
def popLyapunov {N : ℕ} (m : ℕ) (x : Fin N → ℕ) : ℝ :=
  (1 + (stateNorm x : ℝ)) ^ m

theorem popLyapunov_def {N : ℕ} (m : ℕ) :
    popLyapunov (N := N) m = fun x ↦ (1 + (stateNorm x : ℝ)) ^ m := by rfl

@[simp, grind =]
theorem popLyapunov_apply {N : ℕ} (m : ℕ) (x : Fin N → ℕ) :
    popLyapunov m x = (1 + (stateNorm x : ℝ)) ^ m := by rfl

theorem popLyapunov_zero {N : ℕ} (x : Fin N → ℕ) :
    popLyapunov 0 x = 1 := by
  simp [popLyapunov]

theorem popLyapunov_ge_one {N : ℕ} (m : ℕ) (x : Fin N → ℕ) :
    1 ≤ popLyapunov m x := by
  rw [popLyapunov_apply]
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)])

theorem popLyapunov_pos {N : ℕ} (m : ℕ) (x : Fin N → ℕ) :
    0 < popLyapunov m x :=
  lt_of_lt_of_le zero_lt_one (popLyapunov_ge_one m x)

theorem popLyapunov_nonneg {N : ℕ} (m : ℕ) (x : Fin N → ℕ) :
    0 ≤ popLyapunov m x :=
  (popLyapunov_pos m x).le

theorem popLyapunov_mono_degree {N : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : Fin N → ℕ) :
    popLyapunov m₁ x ≤ popLyapunov m₂ x := by
  rw [popLyapunov_apply, popLyapunov_apply]
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]) h

theorem popLyapunov_mul {N : ℕ} (m₁ m₂ : ℕ) (x : Fin N → ℕ) :
    popLyapunov m₁ x * popLyapunov m₂ x = popLyapunov (m₁ + m₂) x := by
  simp only [popLyapunov_apply, pow_add]

/-- Every sublevel set $\{x \in \mathbb{N}^N : (1 + \lvert x \rvert)^m \le B\}$ with $m \ge 1$ is
finite. -/
theorem finite_sublevel_popLyapunov {N m : ℕ} (hm : 1 ≤ m) (B : ℝ) :
    {x : Fin N → ℕ | popLyapunov m x ≤ B}.Finite := by
  have hsub : {x : Fin N → ℕ | popLyapunov m x ≤ B} ⊆
      Set.pi Set.univ fun _ : Fin N ↦ Set.Iic ⌊B⌋₊ := by
    intro x hx c _
    have h1 : 1 + (stateNorm x : ℝ) ≤ popLyapunov m x := by
      simpa [popLyapunov_apply] using popLyapunov_mono_degree hm x
    have hx' : popLyapunov m x ≤ B := hx
    have hnorm : (stateNorm x : ℝ) ≤ B := by linarith
    have hxc : x c ≤ stateNorm x := by
      rw [stateNorm_apply]
      exact Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    exact Nat.le_floor ((Nat.cast_le.mpr hxc).trans hnorm)
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic ⌊B⌋₊).subset hsub

/-- Polynomial-growth bridge: every `HasPolyGrowth` observable is dominated by a constant multiple
of some `popLyapunov m`. -/
theorem hasPolyGrowth_le_mul_popLyapunov {N : ℕ} {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ m : ℕ, ∀ x : Fin N → ℕ, |f x| ≤ K * popLyapunov m x := by
  simpa only [popLyapunov_apply] using (hasPolyGrowth_iff_nat_pow f).mp hf

/-- Squaring a `popLyapunov m` bound yields a `popLyapunov (2 * m)` bound. -/
theorem sq_le_mul_popLyapunov {N : ℕ} {g : (Fin N → ℕ) → ℝ} {K : ℝ} {m : ℕ}
    (hg : ∀ x : Fin N → ℕ, |g x| ≤ K * popLyapunov m x) :
    ∀ x : Fin N → ℕ, g x ^ 2 ≤ K ^ 2 * popLyapunov (2 * m) x := by
  intro x
  have hsq : |g x| ^ 2 ≤ (K * popLyapunov m x) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  rw [sq_abs, mul_pow, popLyapunov_apply, ← pow_mul, mul_comm m 2] at hsq
  simpa only [popLyapunov_apply] using hsq

end PopLyapunov

/-! ### 2. Polynomial Lyapunov Drift Bounds -/

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Maximum $\ell^1$ stoichiometric jump size
$S = \max_{1 \le k \le M} \sum_{c=1}^N \lvert \zeta_{k,c} \rvert$ of a reaction network. -/
def maxStoichNorm (net : ReactionNetwork N M d) : ℕ :=
  Finset.univ.sup fun k : Fin M ↦ ∑ c : Fin N, (net.stoich k c).natAbs

theorem maxStoichNorm_def (net : ReactionNetwork N M d) :
    net.maxStoichNorm = Finset.univ.sup fun k : Fin M ↦ ∑ c : Fin N, (net.stoich k c).natAbs :=
  by rfl

theorem sum_natAbs_stoich_le_maxStoichNorm (net : ReactionNetwork N M d) (k : Fin M) :
    (∑ c : Fin N, (net.stoich k c).natAbs) ≤ net.maxStoichNorm :=
  Finset.le_sup (f := fun j : Fin M ↦ ∑ c : Fin N, (net.stoich j c).natAbs) (Finset.mem_univ k)

theorem stateNorm_srnJumpMap_le (net : ReactionNetwork N M d) (k : Fin M) (x : Fin N → ℕ) :
    stateNorm (net.srnJumpMap k x) ≤ stateNorm x + net.maxStoichNorm := by
  rw [srnJumpMap_apply]
  exact (stateNorm_displaceState_le (net.stoich k) x).trans
    (Nat.add_le_add_left (net.sum_natAbs_stoich_le_maxStoichNorm k) _)

private lemma pow_add_sub_pow_le {a S : ℝ} (ha : 1 ≤ a) (hS : 0 ≤ S) {m : ℕ} (_hm : 1 ≤ m) :
    (a + S) ^ m - a ^ m ≤ ((1 + S) ^ m - 1) * a ^ (m - 1) := by
  have hbin1 : (a + S) ^ m = ∑ j ∈ Finset.range (m + 1), a ^ j * S ^ (m - j) * (m.choose j) :=
    add_pow a S m
  have hbin2 : (1 + S) ^ m = ∑ j ∈ Finset.range (m + 1), (1 : ℝ) ^ j * S ^ (m - j) * (m.choose j) :=
    add_pow 1 S m
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one] at hbin1 hbin2
  simp only [one_pow, one_mul] at hbin2
  have hsub1 : (a + S) ^ m - a ^ m = ∑ j ∈ Finset.range m, a ^ j * S ^ (m - j) * (m.choose j) := by
    linarith
  have hsub2 : (1 + S) ^ m - 1 = ∑ j ∈ Finset.range m, S ^ (m - j) * (m.choose j) := by
    linarith
  rw [hsub1, hsub2, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjle : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  have hpow : a ^ j ≤ a ^ (m - 1) := pow_le_pow_right₀ ha hjle
  have hfac : 0 ≤ S ^ (m - j) * (m.choose j : ℝ) := by positivity
  calc a ^ j * S ^ (m - j) * (m.choose j : ℝ)
      = (S ^ (m - j) * (m.choose j : ℝ)) * a ^ j := by ring
    _ ≤ (S ^ (m - j) * (m.choose j : ℝ)) * a ^ (m - 1) := mul_le_mul_of_nonneg_left hpow hfac

private lemma srnGenerator_popLyapunov_le_of_bounds (net : ReactionNetwork N M d) (ξ : Fin d → ℝ)
    {C : ℝ} (_hC : 0 ≤ C) (hnn : ∀ k x, 0 ≤ net.propensity k x ξ)
    (hadm : ∀ k x, 0 < net.propensity k x ξ → IsAdmissibleStep (net.stoich k) x)
    (hpos : ∀ x : Fin N → ℕ,
      (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x ξ) ≤ C * (1 + (stateNorm x : ℝ)))
    (m : ℕ) (x : Fin N → ℕ) :
    net.srnGenerator ξ (popLyapunov m) x ≤
      C * ((1 + (net.maxStoichNorm : ℝ)) ^ m - 1) * popLyapunov m x := by
  rcases m with _ | m'
  · simp [srnGenerator_apply, stateDiff_apply]
  · set m := m' + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m')
    set S : ℝ := (net.maxStoichNorm : ℝ)
    set a : ℝ := 1 + (stateNorm x : ℝ)
    have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]
    have hS : 0 ≤ S := Nat.cast_nonneg _
    have hK_nn : 0 ≤ (1 + S) ^ m - 1 := by
      have : (1 : ℝ) ≤ (1 + S) ^ m := one_le_pow₀ (by linarith)
      linarith
    rw [srnGenerator_apply]
    have hsplit : (∑ k : Fin M, net.propensity k x ξ * stateDiff (net.stoich k) (popLyapunov m) x) =
        (∑ k ∈ positiveDriftSet net.stoich,
          net.propensity k x ξ * stateDiff (net.stoich k) (popLyapunov m) x) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ ¬ 0 < ∑ c : Fin N, net.stoich k c),
          net.propensity k x ξ * stateDiff (net.stoich k) (popLyapunov m) x) := by
      rw [positiveDriftSet_def, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hnonpos :
        (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ ¬ 0 < ∑ c : Fin N, net.stoich k c),
          net.propensity k x ξ * stateDiff (net.stoich k) (popLyapunov m) x) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hk_le : ∑ c : Fin N, net.stoich k c ≤ 0 := not_lt.mp (Finset.mem_filter.mp hk).2
      rcases eq_or_lt_of_le (hnn k x) with h0 | hlt
      · rw [← h0, zero_mul]
      · have hstep := hadm k x hlt
        have hnorm_le : stateNorm (displaceState (net.stoich k) x) ≤ stateNorm x := by
          have hz := stateNorm_displaceState_of_admissible hstep
          omega
        have hdiff_le : stateDiff (net.stoich k) (popLyapunov m) x ≤ 0 := by
          rw [stateDiff_apply, popLyapunov_apply, popLyapunov_apply]
          have hbase : 1 + (stateNorm (displaceState (net.stoich k) x) : ℝ) ≤ a := by
            dsimp [a]; gcongr
          have hpow := pow_le_pow_left₀
            (by linarith [Nat.cast_nonneg (α := ℝ) (stateNorm (displaceState (net.stoich k) x))])
            hbase m
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hlt.le hdiff_le
    have hpos_sum :
        (∑ k ∈ positiveDriftSet net.stoich,
          net.propensity k x ξ * stateDiff (net.stoich k) (popLyapunov m) x) ≤
        (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x ξ) *
          (((1 + S) ^ m - 1) * a ^ (m - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hnn k x)
      rw [stateDiff_apply, popLyapunov_apply, popLyapunov_apply]
      have hnorm : 1 + (stateNorm (displaceState (net.stoich k) x) : ℝ) ≤ a + S := by
        have hle := net.stateNorm_srnJumpMap_le k x
        rw [srnJumpMap_apply] at hle
        have hcast : (stateNorm (displaceState (net.stoich k) x) : ℝ) ≤
            (stateNorm x : ℝ) + (net.maxStoichNorm : ℝ) := by
          exact_mod_cast hle
        dsimp [a, S]; linarith
      have hpow : (1 + (stateNorm (displaceState (net.stoich k) x) : ℝ)) ^ m ≤ (a + S) ^ m :=
        pow_le_pow_left₀
          (by linarith [Nat.cast_nonneg (α := ℝ) (stateNorm (displaceState (net.stoich k) x))])
          hnorm m
      exact (sub_le_sub_right hpow (a ^ m)).trans (pow_add_sub_pow_le ha hS hm)
    have hbound :
        (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x ξ) *
          (((1 + S) ^ m - 1) * a ^ (m - 1)) ≤
        C * ((1 + S) ^ m - 1) * popLyapunov m x := by
      have ha_pow : a * a ^ (m - 1) = popLyapunov m x := by
        rw [popLyapunov_apply]
        change a * a ^ m' = a ^ (m' + 1)
        rw [pow_succ']
      calc (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x ξ) *
              (((1 + S) ^ m - 1) * a ^ (m - 1))
          ≤ (C * a) * (((1 + S) ^ m - 1) * a ^ (m - 1)) :=
            mul_le_mul_of_nonneg_right (hpos x) (by positivity)
        _ = C * ((1 + S) ^ m - 1) * (a * a ^ (m - 1)) := by ring
        _ = C * ((1 + S) ^ m - 1) * popLyapunov m x := by rw [ha_pow]
    linarith

/-- Uniform polynomial Lyapunov drift bound across a parameter region $U$ under
`SatisfiesPropensityDynkinOn`. -/
theorem srnGenerator_popLyapunov_le_of_dynkinOn {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ ξ ∈ U, ∀ x : Fin N → ℕ,
      net.srnGenerator ξ (popLyapunov m) x ≤ c * popLyapunov m x := by
  obtain ⟨hnn, hadm, C, hC, hpos⟩ := (satisfiesPropensityDynkinOn_def net U).mp hdyn
  refine ⟨C * ((1 + (net.maxStoichNorm : ℝ)) ^ m - 1), ?_, fun ξ hξ x ↦
    net.srnGenerator_popLyapunov_le_of_bounds ξ hC.le (fun k y ↦ hnn k y ξ hξ)
      (fun k y hlt ↦ hadm k y ξ hξ hlt) (fun y ↦ hpos y ξ hξ) m x⟩
  have h1 : (1 : ℝ) ≤ (1 + (net.maxStoichNorm : ℝ)) ^ m :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) net.maxStoichNorm])
  exact mul_nonneg hC.le (sub_nonneg.mpr h1)

/-- Pointwise polynomial Lyapunov drift bound at a single parameter $\theta$ under nonnegativity and
`SatisfiesPropensityDynkinAt`. -/
theorem srnGenerator_popLyapunov_le_of_dynkinAt {net : ReactionNetwork N M d} {θ : Fin d → ℝ}
    (hnn : ∀ k x, 0 ≤ net.propensity k x θ) (hdyn : net.SatisfiesPropensityDynkinAt θ) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ x : Fin N → ℕ,
      net.srnGenerator θ (popLyapunov m) x ≤ c * popLyapunov m x := by
  obtain ⟨hadm, C, hC, hpos⟩ := (satisfiesPropensityDynkinAt_def net θ).mp hdyn
  refine ⟨C * ((1 + (net.maxStoichNorm : ℝ)) ^ m - 1), ?_, fun x ↦
    net.srnGenerator_popLyapunov_le_of_bounds θ hC.le hnn hadm hpos m x⟩
  have h1 : (1 : ℝ) ≤ (1 + (net.maxStoichNorm : ℝ)) ^ m :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) net.maxStoichNorm])
  exact mul_nonneg hC.le (sub_nonneg.mpr h1)

/-! ### 3. Non-Explosion, Uniform Moment Bounds, and Dynkin's Formula -/

/-- Almost-sure finiteness of jump counts at every horizon under `SatisfiesPropensityDynkinOn`. -/
theorem ae_jumpCountAt_lt_top_of_dynkinOn {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ} (hξ : ξ ∈ U) (x₀ : Fin N → ℕ) :
    ∀ᵐ ω ∂net.srnLaw ξ x₀, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ := by
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  obtain ⟨c, _, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn 1
  rw [srnLaw_def]
  exact ae_jumpCountAt_lt_top_of_lyapunov net.srnJumpMap
    (fun k x ↦ by rw [srnRate_apply]; exact hnn k x ξ hξ)
    (popLyapunov_nonneg 1) (finite_sublevel_popLyapunov le_rfl)
    (fun x ↦ by rw [← srnGenerator_def]; exact hdrift ξ hξ x) x₀

/-- Almost-sure divergence of jump times to $\infty$ under `SatisfiesPropensityDynkinOn`. -/
theorem ae_tendsto_jumpTime_nhds_top_of_dynkinOn {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) (x₀ : Fin N → ℕ) :
    ∀ᵐ ω ∂net.srnLaw ξ x₀, Tendsto (jumpTime ω) atTop (𝓝 ⊤) :=
  (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hξ x₀).mono
    fun _ h ↦ tendsto_jumpTime_nhds_top_iff.mpr h

/-- Integrability of `popLyapunov m` along the SRN trajectory under `SatisfiesPropensityDynkinOn`.
-/
theorem integrable_popLyapunov_jumpProcess_of_dynkinOn {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) (m : ℕ) (t : ℝ≥0) (x₀ : Fin N → ℕ) :
    Integrable (fun ω ↦ popLyapunov m (jumpProcess ω t)) (net.srnLaw ξ x₀) := by
  rcases m with _ | m'
  · simpa only [popLyapunov_zero] using integrable_const (1 : ℝ)
  · have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
    obtain ⟨c, _, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn (m' + 1)
    rw [srnLaw_def]
    exact integrable_lyapunov_jumpProcess net.srnJumpMap
      (fun k x ↦ by rw [srnRate_apply]; exact hnn k x ξ hξ)
      (popLyapunov_nonneg _) (finite_sublevel_popLyapunov (Nat.succ_le_succ (Nat.zero_le m')))
      (fun x ↦ by rw [← srnGenerator_def]; exact hdrift ξ hξ x) t x₀

/-- Uniform exponential moment bound for `popLyapunov m` across $\xi \in U$. -/
theorem integral_popLyapunov_jumpProcess_le_of_dynkinOn {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ ξ ∈ U, ∀ (t : ℝ≥0) (x₀ : Fin N → ℕ),
      ∫ ω, popLyapunov m (jumpProcess ω t) ∂net.srnLaw ξ x₀ ≤
        Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by
  rcases m with _ | m'
  · refine ⟨0, le_rfl, fun ξ _ t x₀ ↦ ?_⟩
    simp
  · have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
    obtain ⟨c, hc, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn (m' + 1)
    refine ⟨c, hc, fun ξ hξ t x₀ ↦ ?_⟩
    rw [srnLaw_def]
    exact integral_jumpProcess_le_of_lyapunov net.srnJumpMap
      (fun k x ↦ by rw [srnRate_apply]; exact hnn k x ξ hξ)
      (popLyapunov_nonneg _) (finite_sublevel_popLyapunov (Nat.succ_le_succ (Nat.zero_le m')))
      hc (fun x ↦ by rw [← srnGenerator_def]; exact hdrift ξ hξ x) t x₀

/-- Every observable of polynomial growth is Bochner integrable along the SRN trajectory. -/
theorem integrable_jumpProcess_of_polyGrowth {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ} (hξ : ξ ∈ U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (t : ℝ≥0) (x₀ : Fin N → ℕ) :
    Integrable (fun ω ↦ f (jumpProcess ω t)) (net.srnLaw ξ x₀) := by
  obtain ⟨K, hK, m, hbound⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  refine Integrable.mono'
    ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hξ m t x₀).const_mul K)
    ((measurable_of_countable f).comp (measurable_jumpProcess t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbound _))

/-- Uniform polynomial moment bound on `expectedOutput` across $\xi \in U$:
$\lvert \Psi_\xi(x_0, f, t) \rvert \le K e^{c t} (1 + \lvert x_0 \rvert)^m$. -/
theorem abs_expectedOutput_le_of_polyGrowth {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ m : ℕ, ∀ ξ ∈ U, ∀ (t : ℝ≥0) (x₀ : Fin N → ℕ),
      |net.expectedOutput ξ x₀ f t| ≤ K * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by
  obtain ⟨K, hK, m, hbound⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c, hc, hmom⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn m
  refine ⟨K, hK, c, hc, m, fun ξ hξ t x₀ ↦ ?_⟩
  rw [expectedOutput_def]
  have hintV := net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hξ m t x₀
  have hintf := net.integrable_jumpProcess_of_polyGrowth hdyn hξ hf t x₀
  calc |∫ ω, f (jumpProcess ω t) ∂net.srnLaw ξ x₀|
      ≤ ∫ ω, |f (jumpProcess ω t)| ∂net.srnLaw ξ x₀ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * popLyapunov m (jumpProcess ω t) ∂net.srnLaw ξ x₀ :=
        integral_mono hintf.abs (hintV.const_mul K) fun _ ↦ hbound _
    _ = K * ∫ ω, popLyapunov m (jumpProcess ω t) ∂net.srnLaw ξ x₀ := integral_const_mul _ _
    _ ≤ K * (Real.exp (c * (t : ℝ)) * popLyapunov m x₀) :=
        mul_le_mul_of_nonneg_left (hmom ξ hξ t x₀) hK
    _ = K * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by ring

/-- Pointwise Dynkin's formula for an SRN at parameter $\theta$ when both $f$ and
$\mathbb{A}_\theta f$ have polynomial growth. -/
theorem srn_dynkin_formula_of_dynkinAt {net : ReactionNetwork N M d} {θ : Fin d → ℝ}
    (hnn : ∀ k x, 0 ≤ net.propensity k x θ) (hdyn : net.SatisfiesPropensityDynkinAt θ)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (hAf : HasPolyGrowth (net.srnGenerator θ f))
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.expectedOutput θ x₀ f T - f x₀ =
      ∫ s in (0 : ℝ)..(T : ℝ), net.expectedOutput θ x₀ (net.srnGenerator θ f) s.toNNReal := by
  obtain ⟨K₁, hK₁, m₁, hf₁⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨K₂, hK₂, m₂, hf₂⟩ := hasPolyGrowth_le_mul_popLyapunov hAf
  let m : ℕ := max (max m₁ m₂) 1
  let K : ℝ := max K₁ K₂
  have hm : 1 ≤ m := le_max_right _ _
  have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
  have hf_le : ∀ x, |f x| ≤ K * popLyapunov m x := fun x ↦
    (hf₁ x).trans (mul_le_mul (le_max_left _ _)
      (popLyapunov_mono_degree ((le_max_left _ _).trans (le_max_left _ _)) x)
      (popLyapunov_nonneg _ _) hK)
  have hAf_le : ∀ x, |net.srnGenerator θ f x| ≤ K * popLyapunov m x := fun x ↦
    (hf₂ x).trans (mul_le_mul (le_max_right _ _)
      (popLyapunov_mono_degree ((le_max_right _ _).trans (le_max_left _ _)) x)
      (popLyapunov_nonneg _ _) hK)
  obtain ⟨c, _, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinAt hnn hdyn (2 * m)
  have hrate_nn : ∀ k x, 0 ≤ net.srnRate θ k x := fun k x ↦ by
    rw [srnRate_apply]; exact hnn k x
  have hdrift' : ∀ x, jumpOp net.srnJumpMap (net.srnRate θ) (popLyapunov (2 * m)) x ≤
      c * popLyapunov (2 * m) x := fun x ↦ by
    rw [← srnGenerator_def]; exact hdrift x
  have hAf_sq : ∀ x, jumpOp net.srnJumpMap (net.srnRate θ) f x ^ 2 ≤
      K ^ 2 * popLyapunov (2 * m) x := fun x ↦ by
    rw [← srnGenerator_def]; exact sq_le_mul_popLyapunov hAf_le x
  simpa only [expectedOutput_def, srnLaw_def, srnGenerator_def] using
    integral_jumpProcess_sub_eq_integral_jumpOp_of_lyapunov net.srnJumpMap hrate_nn
      (popLyapunov_nonneg (2 * m)) (finite_sublevel_popLyapunov (by omega)) hdrift'
      (sq_le_mul_popLyapunov hf_le) hAf_sq T x₀

/-- Dynkin's formula for an SRN under `SatisfiesPropensityDynkinOn` when $f$ and
$\mathbb{A}_\theta f$ have polynomial growth. -/
theorem srn_dynkin_formula {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (hAf : HasPolyGrowth (net.srnGenerator θ f))
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.expectedOutput θ x₀ f T - f x₀ =
      ∫ s in (0 : ℝ)..(T : ℝ), net.expectedOutput θ x₀ (net.srnGenerator θ f) s.toNNReal := by
  obtain ⟨hnn, hadm, C, hC, hpos⟩ := (satisfiesPropensityDynkinOn_def net U).mp hdyn
  exact net.srn_dynkin_formula_of_dynkinAt (fun k x ↦ hnn k x θ hθ)
    ((satisfiesPropensityDynkinAt_def net θ).mpr
      ⟨fun k x hlt ↦ hadm k x θ hθ hlt, C, hC, fun x ↦ hpos x θ hθ⟩) hf hAf x₀ T

end ReactionNetwork

/-! ### 4. Stopped Sublevel Network and Matrix Exponential Semigroup -/

section StoppedSublevel

/-- Population sublevel domain $D_B = \{x \in \mathbb{N}^N : 1 + \lvert x \rvert \le B\}$. -/
def stoppedDomain {N : ℕ} (B : ℝ) : Set (Fin N → ℕ) :=
  {x : Fin N → ℕ | popLyapunov 1 x ≤ B}

theorem stoppedDomain_def {N : ℕ} (B : ℝ) :
    stoppedDomain (N := N) B = {x : Fin N → ℕ | popLyapunov 1 x ≤ B} := by rfl

@[simp, grind =]
theorem mem_stoppedDomain_iff {N : ℕ} {B : ℝ} {x : Fin N → ℕ} :
    x ∈ stoppedDomain B ↔ popLyapunov 1 x ≤ B := by rfl

theorem finite_stoppedDomain {N : ℕ} (B : ℝ) :
    (stoppedDomain (N := N) B).Finite :=
  finite_sublevel_popLyapunov le_rfl B

namespace ReactionNetwork

variable {N M d : ℕ}

/-- One-step invariant finite domain
$D_B^+ = \{x \in \mathbb{N}^N : 1 + \lvert x \rvert \le B + S\}$ containing every single-reaction
image of `stoppedDomain B`. -/
def stoppedDomainPlus (net : ReactionNetwork N M d) (B : ℝ) : Set (Fin N → ℕ) :=
  stoppedDomain (B + (net.maxStoichNorm : ℝ))

theorem stoppedDomainPlus_def (net : ReactionNetwork N M d) (B : ℝ) :
    net.stoppedDomainPlus B = stoppedDomain (B + (net.maxStoichNorm : ℝ)) := by rfl

@[simp, grind =]
theorem mem_stoppedDomainPlus_iff (net : ReactionNetwork N M d) {B : ℝ} {x : Fin N → ℕ} :
    x ∈ net.stoppedDomainPlus B ↔ popLyapunov 1 x ≤ B + (net.maxStoichNorm : ℝ) := by rfl

theorem finite_stoppedDomainPlus (net : ReactionNetwork N M d) (B : ℝ) :
    (net.stoppedDomainPlus B).Finite :=
  finite_stoppedDomain (B + (net.maxStoichNorm : ℝ))

instance instFintypeStoppedDomainPlus (net : ReactionNetwork N M d) (B : ℝ) :
    Fintype ↥(net.stoppedDomainPlus B) :=
  (net.finite_stoppedDomainPlus B).fintype

theorem stoppedDomain_subset_stoppedDomainPlus (net : ReactionNetwork N M d) (B : ℝ) :
    stoppedDomain B ⊆ net.stoppedDomainPlus B := by
  intro x hx
  rw [mem_stoppedDomainPlus_iff]
  rw [mem_stoppedDomain_iff] at hx
  linarith [Nat.cast_nonneg (α := ℝ) net.maxStoichNorm]

theorem srnJumpMap_mem_stoppedDomainPlus (net : ReactionNetwork N M d) {B : ℝ} (k : Fin M)
    {x : Fin N → ℕ} (hx : x ∈ stoppedDomain B) :
    net.srnJumpMap k x ∈ net.stoppedDomainPlus B := by
  rw [mem_stoppedDomainPlus_iff, popLyapunov_apply, pow_one]
  rw [mem_stoppedDomain_iff, popLyapunov_apply, pow_one] at hx
  have hcast : (stateNorm (net.srnJumpMap k x) : ℝ) ≤
      (stateNorm x : ℝ) + (net.maxStoichNorm : ℝ) := by
    exact_mod_cast net.stateNorm_srnJumpMap_le k x
  linarith

/-- Propensity rates stopped (zeroed) outside `stoppedDomain B`. -/
def stoppedSrnPropensity (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ) :
    Fin M → (Fin N → ℕ) → ℝ :=
  stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)

theorem stoppedSrnPropensity_def (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ) :
    net.stoppedSrnPropensity B ξ = stoppedJumpRate (stoppedDomain B) (net.srnRate ξ) := by rfl

@[simp, grind =]
theorem stoppedSrnPropensity_apply (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ)
    (k : Fin M) (x : Fin N → ℕ) :
    net.stoppedSrnPropensity B ξ k x = stoppedJumpRate (stoppedDomain B) (net.srnRate ξ) k x :=
  by rfl

/-- Expected output of the sublevel-stopped SRN at cutoff $B$. -/
def stoppedExpectedOutput (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, f (jumpProcess ω t) ∂jumpChainLaw net.srnJumpMap
    (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x

theorem stoppedExpectedOutput_def (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedExpectedOutput B ξ x f t =
      ∫ ω, f (jumpProcess ω t) ∂jumpChainLaw net.srnJumpMap
        (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x := by rfl

/-- Uniform $O(B^{-1/2})$ finite-state sublevel truncation error bound across $\xi \in U$,
$B > 0$, $t \in \mathbb{R}_+$, and $x_0 \in \mathbb{N}^N$. -/
theorem abs_expectedOutput_sub_stopped_le {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ m : ℕ, 1 ≤ m ∧
      ∀ ξ ∈ U, ∀ {B : ℝ}, 0 < B → ∀ (t : ℝ≥0) (x₀ : Fin N → ℕ),
        |net.expectedOutput ξ x₀ f t - net.stoppedExpectedOutput B ξ x₀ f t| ≤
          K * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ / Real.sqrt B := by
  obtain ⟨K₀, hK₀, m₀, hf₀⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  let m : ℕ := max (2 * m₀) 1
  have hm : 1 ≤ m := le_max_right _ _
  have hsq : ∀ x : Fin N → ℕ, f x ^ 2 ≤ K₀ ^ 2 * popLyapunov m x := fun x ↦
    (sq_le_mul_popLyapunov hf₀ x).trans
      (mul_le_mul_of_nonneg_left (popLyapunov_mono_degree (le_max_left _ _) x) (sq_nonneg K₀))
  obtain ⟨cV, hcV, hdriftV⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn 1
  obtain ⟨cW, hcW, hdriftW⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn m
  let c : ℝ := max cV cW
  have hc : 0 ≤ c := hcV.trans (le_max_left _ _)
  refine ⟨K₀ ^ 2 + 1, by positivity, c, hc, m, hm, fun ξ hξ {B} hB t x₀ ↦ ?_⟩
  rw [expectedOutput_def, srnLaw_def, stoppedExpectedOutput_def, stoppedDomain_def]
  have hbound := abs_integral_jumpProcess_sub_stoppedJumpRate_le
    (Δ := net.srnJumpMap) (Δ' := net.srnJumpMap) (Φ := net.srnRate ξ)
    (fun k x ↦ by rw [srnRate_apply]; exact hnn k x ξ hξ)
    (popLyapunov_nonneg 1) (finite_sublevel_popLyapunov le_rfl)
    hcV (fun x ↦ by rw [← srnGenerator_def]; exact hdriftV ξ hξ x)
    (popLyapunov_nonneg m) (finite_sublevel_popLyapunov hm)
    hcW (fun x ↦ by rw [← srnGenerator_def]; exact hdriftW ξ hξ x)
    hB (fun _ _ _ ↦ rfl) (sq_nonneg K₀) hsq t x₀
  refine hbound.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg B))
  have hexpV : Real.exp (cV * (t : ℝ)) ≤ Real.exp (c * (t : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) t.coe_nonneg)
  have hexpW : Real.exp (cW * (t : ℝ)) ≤ Real.exp (c * (t : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) t.coe_nonneg)
  have hVW : popLyapunov 1 x₀ ≤ popLyapunov m x₀ := popLyapunov_mono_degree hm x₀
  have h1 : K₀ ^ 2 * Real.exp (cW * (t : ℝ)) * popLyapunov m x₀ ≤
      K₀ ^ 2 * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpW (sq_nonneg K₀))
      (popLyapunov_nonneg m x₀)
  have h2 : Real.exp (cV * (t : ℝ)) * popLyapunov 1 x₀ ≤
      Real.exp (c * (t : ℝ)) * popLyapunov m x₀ :=
    mul_le_mul hexpV hVW (popLyapunov_nonneg 1 x₀) (Real.exp_pos _).le
  linarith

/-- Restricted channel jump map on the finite invariant domain `net.stoppedDomainPlus B`. -/
def stoppedSrnJumpMapSub (net : ReactionNetwork N M d) (B : ℝ) (k : Fin M)
    (z : ↥(net.stoppedDomainPlus B)) : ↥(net.stoppedDomainPlus B) :=
  let _ := Classical.dec (z.1 ∈ stoppedDomain B)
  if hz : z.1 ∈ stoppedDomain B then
    ⟨net.srnJumpMap k z.1, net.srnJumpMap_mem_stoppedDomainPlus k hz⟩
  else z

theorem stoppedSrnJumpMapSub_of_mem (net : ReactionNetwork N M d) {B : ℝ} (k : Fin M)
    {z : ↥(net.stoppedDomainPlus B)} (hz : z.1 ∈ stoppedDomain B) :
    net.stoppedSrnJumpMapSub B k z =
      ⟨net.srnJumpMap k z.1, net.srnJumpMap_mem_stoppedDomainPlus k hz⟩ := by
  show net.stoppedSrnJumpMapSub B k z = _
  simp [stoppedSrnJumpMapSub, hz]

theorem stoppedSrnJumpMapSub_of_notMem (net : ReactionNetwork N M d) {B : ℝ} (k : Fin M)
    {z : ↥(net.stoppedDomainPlus B)} (hz : z.1 ∉ stoppedDomain B) :
    net.stoppedSrnJumpMapSub B k z = z := by
  show net.stoppedSrnJumpMapSub B k z = _
  simp [stoppedSrnJumpMapSub, hz]

/-- Restricted stopped propensity rates on `net.stoppedDomainPlus B`. -/
def stoppedSrnRateSub (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ) (k : Fin M)
    (z : ↥(net.stoppedDomainPlus B)) : ℝ :=
  stoppedJumpRate (stoppedDomain B) (net.srnRate ξ) k z.1

theorem stoppedSrnRateSub_def (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ) :
    net.stoppedSrnRateSub B ξ =
      fun k z ↦ stoppedJumpRate (stoppedDomain B) (net.srnRate ξ) k z.1 := by rfl

@[simp, grind =]
theorem stoppedSrnRateSub_apply (net : ReactionNetwork N M d) (B : ℝ) (ξ : Fin d → ℝ)
    (k : Fin M) (z : ↥(net.stoppedDomainPlus B)) :
    net.stoppedSrnRateSub B ξ k z =
      stoppedJumpRate (stoppedDomain B) (net.srnRate ξ) k z.1 := by rfl

theorem stoppedSrnRateSub_of_mem (net : ReactionNetwork N M d) {B : ℝ} (ξ : Fin d → ℝ)
    (k : Fin M) {z : ↥(net.stoppedDomainPlus B)} (hz : z.1 ∈ stoppedDomain B) :
    net.stoppedSrnRateSub B ξ k z = net.propensity k z.1 ξ := by
  rw [stoppedSrnRateSub_apply net, stoppedJumpRate_of_mem _ _ hz, srnRate_apply net]

theorem stoppedSrnRateSub_of_notMem (net : ReactionNetwork N M d) {B : ℝ} (ξ : Fin d → ℝ)
    (k : Fin M) {z : ↥(net.stoppedDomainPlus B)} (hz : z.1 ∉ stoppedDomain B) :
    net.stoppedSrnRateSub B ξ k z = 0 := by
  rw [stoppedSrnRateSub_apply net, stoppedJumpRate_of_notMem _ _ hz]

theorem stoppedSrnRateSub_nonneg (net : ReactionNetwork N M d) (B : ℝ) {ξ : Fin d → ℝ}
    (hnn : ∀ k x, 0 ≤ net.propensity k x ξ) (k : Fin M) (z : ↥(net.stoppedDomainPlus B)) :
    0 ≤ net.stoppedSrnRateSub B ξ k z :=
  stoppedJumpRate_nonneg (Φ := net.srnRate ξ)
    (fun j x ↦ by rw [srnRate_apply]; exact hnn j x) k z.1

/-- Parameter $C^3$ regularity of the restricted stopped propensity rates on `stoppedDomainPlus B`.
-/
theorem contDiffOn_stoppedSrnRateSub {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 3 (net.propensity k x) U)
    (B : ℝ) (k : Fin M) (z : ↥(net.stoppedDomainPlus B)) :
    ContDiffOn ℝ 3 (fun ξ ↦ net.stoppedSrnRateSub B ξ k z) U := by
  by_cases hz : z.1 ∈ stoppedDomain B
  · have heq : (fun ξ ↦ net.stoppedSrnRateSub B ξ k z) = net.propensity k z.1 :=
      funext fun ξ ↦ net.stoppedSrnRateSub_of_mem ξ k hz
    rw [heq]
    exact hreg k z.1
  · have heq : (fun ξ ↦ net.stoppedSrnRateSub B ξ k z) = fun _ ↦ 0 :=
      funext fun ξ ↦ net.stoppedSrnRateSub_of_notMem ξ k hz
    rw [heq]
    exact contDiffOn_const

private def liftStoppedPath (net : ReactionNetwork N M d) (B : ℝ)
    (ω : ℕ → ↥(net.stoppedDomainPlus B) × ℝ≥0∞) : ℕ → (Fin N → ℕ) × ℝ≥0∞ :=
  fun n ↦ ((ω n).1.1, (ω n).2)

private lemma measurable_liftStoppedPath (net : ReactionNetwork N M d) (B : ℝ) :
    Measurable (net.liftStoppedPath B) :=
  measurable_pi_iff.mpr fun n ↦
    (measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply n))).prodMk
      (measurable_snd.comp (measurable_pi_apply n))

private lemma map_liftStoppedPath_jumpChainLaw (net : ReactionNetwork N M d) (B : ℝ)
    {ξ : Fin d → ℝ} (hnn : ∀ k x, 0 ≤ net.propensity k x ξ) {x₀ : Fin N → ℕ}
    (hx₀ : x₀ ∈ net.stoppedDomainPlus B) :
    (jumpChainLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B ξ) ⟨x₀, hx₀⟩).map
        (net.liftStoppedPath B) =
      jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀ := by
  let D := stoppedDomain (N := N) B
  let Dplus := net.stoppedDomainPlus B
  let Δsub := net.stoppedSrnJumpMapSub B
  let Φsub := net.stoppedSrnRateSub B ξ
  let Φstop := stoppedJumpRate D (net.srnRate ξ)
  let f : ↥Dplus × ℝ≥0∞ → (Fin N → ℕ) × ℝ≥0∞ := Prod.map Subtype.val id
  have hf : Measurable f := measurable_subtype_coe.prodMap measurable_id
  have hstep : ∀ s : ↥Dplus × ℝ≥0∞,
      (jumpChainKernel Δsub Φsub s).map f = jumpChainKernel net.srnJumpMap Φstop (f s) := by
    intro s
    rw [jumpChainKernel_apply, jumpChainKernel_apply]
    have : IsProbabilityMeasure ((jumpStepKernel Δsub Φsub s.1).map Subtype.val) :=
      isProbabilityMeasure_iff.mpr (by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
          measure_univ])
    have hprod : ((jumpStepKernel Δsub Φsub s.1).prod (waitingKernel Φsub s.1)).map f =
        ((jumpStepKernel Δsub Φsub s.1).map Subtype.val).prod (waitingKernel Φsub s.1) := by
      refine (Measure.prod_eq fun A C hA hC ↦ ?_).symm
      rw [Measure.map_apply hf (hA.prod hC),
        show f ⁻¹' (A ×ˢ C) = (Subtype.val ⁻¹' A) ×ˢ C from rfl,
        Measure.prod_prod, Measure.map_apply measurable_subtype_coe hA]
    dsimp only [f] at hprod ⊢
    rw [hprod]
    dsimp only [Prod.map_fst, Prod.map_snd, id_eq]
    have hwait : waitingKernel Φsub s.1 = waitingKernel Φstop s.1.1 := rfl
    rw [hwait]
    congr 1
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton y)]
    have h0_sub : ∀ k, 0 ≤ Φsub k s.1 := fun k ↦ net.stoppedSrnRateSub_nonneg B hnn k s.1
    have h0 : ∀ k, 0 ≤ Φstop k s.1.1 := fun k ↦
      stoppedJumpRate_nonneg (Φ := net.srnRate ξ)
        (fun j x ↦ by rw [srnRate_apply]; exact hnn j x) k s.1.1
    by_cases hy : y ∈ Dplus
    · rw [show Subtype.val ⁻¹' ({y} : Set (Fin N → ℕ)) = ({⟨y, hy⟩} : Set ↥Dplus) from by
          ext z; simp [Subtype.ext_iff],
        jumpStepKernel_apply_singleton h0_sub ⟨y, hy⟩, jumpStepKernel_apply_singleton h0 y,
        show totalJumpRate Φsub s.1 = totalJumpRate Φstop s.1.1 from rfl]
      by_cases hpos : 0 < totalJumpRate Φstop s.1.1
      · have hsD : s.1.1 ∈ D := by
          by_contra hnot
          exact (lt_irrefl 0)
            (totalJumpRate_stoppedJumpRate_of_notMem (D := D) (net.srnRate ξ) hnot ▸ hpos)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hΔeq : (Δsub k s.1 = ⟨y, hy⟩) ↔ (net.srnJumpMap k s.1.1 = y) := by
          simp [Δsub, net.stoppedSrnJumpMapSub_of_mem k hsD, Subtype.ext_iff]
        have hrate_eq : Φsub k s.1 = Φstop k s.1.1 := rfl
        by_cases hky : net.srnJumpMap k s.1.1 = y
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hΔeq.mpr hky) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hky h), hrate_eq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hΔeq.mp h) hky),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hky)]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_apply, Set.mem_singleton_iff, Subtype.ext_iff, Pi.one_apply]
    · rw [show Subtype.val ⁻¹' ({y} : Set (Fin N → ℕ)) = (∅ : Set ↥Dplus) from by
          ext z; simp [show z.1 ≠ y from fun h ↦ hy (h ▸ z.2)],
        measure_empty, jumpStepKernel_apply_singleton h0 y]
      split_ifs with hpos
      · have hsD : s.1.1 ∈ D := by
          by_contra hnot
          exact (lt_irrefl 0)
            (totalJumpRate_stoppedJumpRate_of_notMem (D := D) (net.srnRate ξ) hnot ▸ hpos)
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hky ↦ absurd ?_ hy
        rw [← hky]
        exact net.srnJumpMap_mem_stoppedDomainPlus k hsD
      · rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
        simp [show y ≠ s.1.1 from fun h ↦ hy (h ▸ s.1.2)]
  rw [jumpChainLaw_def, jumpChainLaw_def]
  have hcomp := Measure.markovChainLaw_map_comp
    (Measure.dirac (⟨x₀, hx₀⟩, (0 : ℝ≥0∞))) (jumpChainKernel Δsub Φsub)
    (jumpChainKernel net.srnJumpMap Φstop) hf hstep
  rwa [Measure.map_dirac' hf] at hcomp

/-- Finite-state matrix exponential representation of `stoppedExpectedOutput` on
`net.stoppedDomainPlus B`: for $x_0 \in D_B^+$,
$\Psi_\xi^{(B)}(x_0, f, t) = \bigl(\exp(t Q_{\xi, B})(f \circ \mathrm{val})\bigr)(x_0)$. -/
theorem stoppedExpectedOutput_eq_exp_smul_mulVec (net : ReactionNetwork N M d) (B : ℝ)
    {ξ : Fin d → ℝ} (hnn : ∀ k x, 0 ≤ net.propensity k x ξ) {x₀ : Fin N → ℕ}
    (hx₀ : x₀ ∈ net.stoppedDomainPlus B) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedExpectedOutput B ξ x₀ f t =
      (NormedSpace.exp ((t : ℝ) •
        jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B ξ)) *ᵥ
          (f ∘ Subtype.val)) ⟨x₀, hx₀⟩ := by
  rw [stoppedExpectedOutput_def, ← net.map_liftStoppedPath_jumpChainLaw B hnn hx₀]
  have hint :
      ∫ ω, f (jumpProcess ω t)
        ∂(jumpChainLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B ξ) ⟨x₀, hx₀⟩).map
          (net.liftStoppedPath B) =
      ∫ ω, (f ∘ Subtype.val) (jumpProcess ω t)
        ∂jumpChainLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B ξ) ⟨x₀, hx₀⟩ := by
    refine integral_map (net.measurable_liftStoppedPath B).aemeasurable
      ((measurable_of_countable f).comp (measurable_jumpProcess t)).aestronglyMeasurable
  rw [hint]
  exact integral_jumpProcess_eq_exp_smul_mulVec (net.stoppedSrnJumpMapSub B)
    (net.stoppedSrnRateSub_nonneg B hnn) (f ∘ Subtype.val) t ⟨x₀, hx₀⟩

end ReactionNetwork

end StoppedSublevel

/-! ### 5. Lemma A.1 and Piecewise-Constant Jump-Interval Decomposition -/

namespace ReactionNetwork

variable {N M d : ℕ}

theorem totalPropensity_nonneg {net : ReactionNetwork N M d} {θ : Fin d → ℝ}
    (hnn : ∀ k x, 0 ≤ net.propensity k x θ) (x : Fin N → ℕ) :
    0 ≤ net.totalPropensity x θ := by
  rw [totalPropensity_apply]
  exact Finset.sum_nonneg fun k _ ↦ hnn k x

/-- Conditional-expectation form of Lemma A.1 for a `ReactionNetwork`. -/
theorem srn_condExp_intervalIntegral_jumpInterval (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (x₀ : Fin N → ℕ) (T : ℝ≥0) (l : ℕ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (T : ℝ)) (hrate : ∀ x, 0 ≤ net.totalPropensity x θ) :
    (net.srnLaw θ x₀)[fun ω ↦ ∫ s in (0 : ℝ)..
        ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s |
        Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞) l] =ᵐ[net.srnLaw θ x₀]
      {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)}.indicator fun ω ↦
        ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          g s * Real.exp (-net.totalPropensity (ω l).1 θ * s) := by
  simp_rw [srnLaw_def, totalPropensity_def]
  exact condExp_intervalIntegral_jumpInterval net.srnJumpMap (net.srnRate θ) x₀ T l hg
    (fun x ↦ by rw [← net.totalPropensity_def]; exact hrate x)

/-- Weighted set-integral form of Lemma A.1 for a
`ReactionNetwork` against any bounded `Filtration.piLE l`-measurable weight `H`. -/
theorem srn_setIntegral_intervalIntegral_jumpInterval (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (x₀ : Fin N → ℕ) (T : ℝ≥0) (l : ℕ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (T : ℝ))
    {H : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ}
    (hHm : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞) l] H)
    {C : ℝ} (hHb : ∀ ω, |H ω| ≤ C) (hrate : ∀ x, 0 ≤ net.totalPropensity x θ) :
    ∫ ω in {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)},
        H ω * (∫ s in (0 : ℝ)..
          ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) -
            (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s)
      ∂net.srnLaw θ x₀ =
      ∫ ω in {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)},
        H ω * (∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          g s * Real.exp (-net.totalPropensity (ω l).1 θ * s))
      ∂net.srnLaw θ x₀ := by
  simp_rw [srnLaw_def, totalPropensity_def]
  exact setIntegral_intervalIntegral_jumpInterval net.srnJumpMap (net.srnRate θ) x₀ T l hg
    hHm hHb (fun x ↦ by rw [← net.totalPropensity_def]; exact hrate x)

end ReactionNetwork

section JumpIntervalDecomp

private lemma jumpProcess_eq_on_Ioo_min {S : Type*} (ω : ℕ → S × ℝ≥0∞) (T : ℝ≥0) (l : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ioo ((min (jumpTime ω l) (T : ℝ≥0∞)).toReal)
      ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal)) :
    jumpProcess ω s.toNNReal = (ω l).1 := by
  have hτl_nn : 0 ≤ (min (jumpTime ω l) (T : ℝ≥0∞)).toReal := ENNReal.toReal_nonneg
  have hs_pos : 0 < s := lt_of_le_of_lt hτl_nn hs.1
  have hlt_T : jumpTime ω l < (T : ℝ≥0∞) := by
    by_contra hnot
    have hge : (T : ℝ≥0∞) ≤ jumpTime ω l := not_lt.mp hnot
    have hge1 : (T : ℝ≥0∞) ≤ jumpTime ω (l + 1) := hge.trans (monotone_jumpTime ω (Nat.le_succ l))
    rw [min_eq_right hge, min_eq_right hge1] at hs
    exact lt_irrefl _ (hs.1.trans hs.2)
  have hmin_l : min (jumpTime ω l) (T : ℝ≥0∞) = jumpTime ω l := min_eq_left hlt_T.le
  have hl_ne_top : jumpTime ω l ≠ ⊤ := ne_top_of_lt hlt_T
  have hmin1_ne_top : min (jumpTime ω (l + 1)) (T : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have hcoe : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal s hs_pos.le]
  have h1 : jumpTime ω l ≤ ((s.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [hcoe, ← ENNReal.ofReal_toReal hl_ne_top]
    exact ENNReal.ofReal_le_ofReal (hmin_l ▸ hs.1.le)
  have h2 : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < jumpTime ω (l + 1) := by
    rw [hcoe]
    have hlt_min : ENNReal.ofReal s < min (jumpTime ω (l + 1)) (T : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hmin1_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs_pos hs.2)).mpr hs.2
    exact hlt_min.trans_le (min_le_left _ _)
  exact jumpProcess_eq_of_mem h1 h2

private lemma intervalIntegrable_jumpProcess_subinterval {S : Type*} (ω : ℕ → S × ℝ≥0∞)
    (T : ℝ≥0) {H : S → ℝ → ℝ} (hH : ∀ x, IntervalIntegrable (H x) volume 0 (T : ℝ)) (l : ℕ) :
    IntervalIntegrable (fun s ↦ H (jumpProcess ω s.toNNReal) s) volume
      ((min (jumpTime ω l) (T : ℝ≥0∞)).toReal) ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal) ∧
    ∫ s in ((min (jumpTime ω l) (T : ℝ≥0∞)).toReal)..
        ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal), H (jumpProcess ω s.toNNReal) s =
      ∫ s in ((min (jumpTime ω l) (T : ℝ≥0∞)).toReal)..
        ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal), H (ω l).1 s := by
  let a := (min (jumpTime ω l) (T : ℝ≥0∞)).toReal
  let b := (min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal
  have hmin_le : min (jumpTime ω l) (T : ℝ≥0∞) ≤ min (jumpTime ω (l + 1)) (T : ℝ≥0∞) :=
    min_le_min_right (T : ℝ≥0∞) (monotone_jumpTime ω (Nat.le_succ l))
  have hab : a ≤ b := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)) hmin_le
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hbT : b ≤ (T : ℝ) := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right (jumpTime ω (l + 1)) (T : ℝ≥0∞))
    simpa [b] using this
  have hH_sub : IntervalIntegrable (H (ω l).1) volume a b :=
    (hH (ω l).1).mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha0 (hab.trans hbT))
      (Set.mem_uIcc_of_le (ha0.trans hab) hbT))
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → H (jumpProcess ω s.toNNReal) s = H (ω l).1 s := by
    rw [Set.uIoc_of_le hab]
    have hneq : ∀ᵐ s : ℝ ∂volume, s ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hneq] with s hsb hs
    rw [jumpProcess_eq_on_Ioo_min ω T l ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩]
  refine ⟨hH_sub.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_),
    intervalIntegral.integral_congr_ae hae⟩
  exact hae.mono fun _ h hs ↦ (h hs).symm

/-- If `jumpCountAt ω T < ⊤` and every state section `H x` is interval-integrable on `[0, T]`, then
the trajectory composition `s ↦ H (jumpProcess ω s.toNNReal) s` is interval-integrable on `[0, T]`.
-/
theorem intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top {S : Type*} {ω : ℕ → S × ℝ≥0∞}
    {T : ℝ≥0} (hfin : jumpCountAt ω T < ⊤) {H : S → ℝ → ℝ}
    (hH : ∀ x, IntervalIntegrable (H x) volume 0 (T : ℝ)) :
    IntervalIntegrable (fun s ↦ H (jumpProcess ω s.toNNReal) s) volume 0 (T : ℝ) := by
  obtain ⟨K, hK⟩ := exists_jumpCountAt_eq_natCast hfin.ne
  obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK
  let τ : ℕ → ℝ := fun l ↦ (min (jumpTime ω l) (T : ℝ≥0∞)).toReal
  have hτ0 : τ 0 = 0 := by simp [τ, jumpTime_zero]
  have hτK : τ (K + 1) = (T : ℝ) := by simp [τ, min_eq_right hK_gt.le]
  rw [← hτ0, ← hτK]
  have hstep : ∀ n : ℕ, IntervalIntegrable (fun s ↦ H (jumpProcess ω s.toNNReal) s) volume
      (τ 0) (τ n) := by
    intro n
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ n ih => exact ih.trans (intervalIntegrable_jumpProcess_subinterval ω T hH n).1
  exact hstep (K + 1)

/-- Piecewise-constant trajectory integral decomposition: whenever `jumpCountAt ω T < ⊤`, the
interval integral `∫ s in 0..T, H (jumpProcess ω s.toNNReal) s` equals the finitely-supported
series over jump intervals `jumpTime ω l < T`. -/
theorem integral_jumpProcess_interval_eq_tsum {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0}
    (hfin : jumpCountAt ω T < ⊤) {H : S → ℝ → ℝ}
    (hH : ∀ x, IntervalIntegrable (H x) volume 0 (T : ℝ)) :
    ∫ s in (0 : ℝ)..(T : ℝ), H (jumpProcess ω s.toNNReal) s =
      ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
        ∫ s in (jumpTime ω l).toReal..(min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal,
          H (ω l).1 s
      else 0 := by
  obtain ⟨K, hK⟩ := exists_jumpCountAt_eq_natCast hfin.ne
  obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK
  let τ : ℕ → ℝ := fun l ↦ (min (jumpTime ω l) (T : ℝ≥0∞)).toReal
  have hτ0 : τ 0 = 0 := by simp [τ, jumpTime_zero]
  have hτK : τ (K + 1) = (T : ℝ) := by simp [τ, min_eq_right hK_gt.le]
  have hsum : ∫ s in (0 : ℝ)..(T : ℝ), H (jumpProcess ω s.toNNReal) s =
      ∑ l ∈ Finset.range (K + 1), ∫ s in (τ l)..(τ (l + 1)), H (jumpProcess ω s.toNNReal) s := by
    rw [← hτ0, ← hτK]
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := τ) (n := K + 1)
      fun l _ ↦ (intervalIntegrable_jumpProcess_subinterval ω T hH l).1).symm
  rw [hsum, tsum_eq_sum (s := Finset.range (K + 1))]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(intervalIntegrable_jumpProcess_subinterval ω T hH l).2]
    by_cases hlt : jumpTime ω l < (T : ℝ≥0∞)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      simp [min_eq_left hlt.le]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      have hge : (T : ℝ≥0∞) ≤ jumpTime ω l := not_lt.mp hlt
      have hge1 : (T : ℝ≥0∞) ≤ jumpTime ω (l + 1) := hge.trans (monotone_jumpTime ω (Nat.le_succ l))
      simp [min_eq_right hge, min_eq_right hge1]
  · intro l hl
    have hge : K + 1 ≤ l := not_lt.mp (Finset.mem_range.not.mp hl)
    have hnot : ¬ jumpTime ω l < (T : ℝ≥0∞) :=
      not_lt.mpr (hK_gt.le.trans (monotone_jumpTime ω hge))
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)

/-- Shifted jump-interval decomposition matching Lemma A.1:
re-indexes each jump interval to start at $0$ with length
$\delta_l = (\sigma_{l+1} \wedge T) - (\sigma_l \wedge T)$. -/
theorem integral_jumpProcess_interval_eq_tsum_shift {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0}
    (hfin : jumpCountAt ω T < ⊤) {H : S → ℝ → ℝ}
    (hH : ∀ x, IntervalIntegrable (H x) volume 0 (T : ℝ)) :
    ∫ s in (0 : ℝ)..(T : ℝ), H (jumpProcess ω s.toNNReal) s =
      ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
        ∫ s in (0 : ℝ)..((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) -
          (min (jumpTime ω l) (T : ℝ≥0∞))).toReal,
            H (ω l).1 ((jumpTime ω l).toReal + s)
      else 0 := by
  rw [integral_jumpProcess_interval_eq_tsum hfin hH]
  refine tsum_congr fun l ↦ ?_
  by_cases hlt : jumpTime ω l < (T : ℝ≥0∞)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    have hmin_l : min (jumpTime ω l) (T : ℝ≥0∞) = jumpTime ω l := min_eq_left hlt.le
    have hmin1_ne : min (jumpTime ω (l + 1)) (T : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have hsub : ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) -
        (min (jumpTime ω l) (T : ℝ≥0∞))).toReal =
        (min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal - (jumpTime ω l).toReal := by
      rw [hmin_l, ENNReal.toReal_sub_of_le (le_min (monotone_jumpTime ω (Nat.le_succ l)) hlt.le)
        hmin1_ne]
    rw [hsub]
    simp only [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]

/-- Almost-sure piecewise-constant trajectory integral decomposition for an SRN under
`SatisfiesPropensityDynkinOn`. -/
theorem ae_integral_jumpProcess_interval_eq_tsum_of_dynkinOn {N M d : ℕ}
    {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ} (hξ : ξ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) {H : (Fin N → ℕ) → ℝ → ℝ}
    (hH : ∀ x, IntervalIntegrable (H x) volume 0 (T : ℝ)) :
    ∀ᵐ ω ∂net.srnLaw ξ x₀,
      ∫ s in (0 : ℝ)..(T : ℝ), H (jumpProcess ω s.toNNReal) s =
        ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
          ∫ s in (jumpTime ω l).toReal..(min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal,
            H (ω l).1 s
        else 0 :=
  (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hξ x₀).mono fun _ hfin ↦
    integral_jumpProcess_interval_eq_tsum (hfin T) hH

end JumpIntervalDecomp

end Papers.arxiv_2410_11471

end
