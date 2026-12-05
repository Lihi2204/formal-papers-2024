module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon Tabular MDPs, Value Functions, and Bellman Variance

This module formalizes finite-horizon non-homogeneous tabular Markov Decision Processes,
policy and optimal Bellman equations, trajectory distributions, occupancy measures, and the
Bellman variance identity (`arXiv:2410.22908`, Section 3 and Appendix E.1).

## Main definitions

* `pmf_toReal_nonneg`, `pmf_toReal_le_one`: basic `[0, 1]` bounds on real probability masses.
* `pmfExpect`, `pmfVar`, `pmfL1Dist`, `pmfTVDist`, `pmfMixture`: finite-support probability
  expectation, variance, `ℓ₁`-distance, total variation distance, and convex mixture on `PMF`.
* `EpisodicMDP`: finite-horizon tabular MDP with deterministic rewards in `[0, 1]`.
* `Policy`: deterministic non-stationary policy `Fin H → S → A`.
* `EpisodicMDP.valueFunc`, `EpisodicMDP.qFunc`, `EpisodicMDP.optValueFunc`,
  `EpisodicMDP.optQFunc`: policy and optimal value / Q-functions (Eqs. (1)–(3)).
* `EpisodicMDP.stateDist`, `EpisodicMDP.occMeasure`, `EpisodicMDP.trajPMF`: step marginals,
  occupancy measures, and trajectory distributions.
* `EpisodicMDP.varValueFunc`, `EpisodicMDP.varQFunc`: Bellman variance functions (Eq. (40)).

## Main results

* `EpisodicMDP.valueFunc_zero_eq_trajExpect`: recursive Bellman value equals expected trajectory
  return (Eq. (1)).
* `EpisodicMDP.bellman_variance_eq`, `EpisodicMDP.bellman_variance_zero_eq`: **Lemma E.3**
  (`lem:bellman_variance`, repaired RHS `σ Q`) and occupancy-measure unrolling.
* `bellman_variance_literal_counterexample`: refutes the literal `Q` typo in Eq. (`eq:bellman_var`).
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators
open Cslib.Probability.PMF

/-- Every probability mass of a `PMF` has nonnegative real part. -/
theorem pmf_toReal_nonneg {α : Type*} (p : PMF α) (x : α) : 0 ≤ (p x).toReal :=
  ENNReal.toReal_nonneg

/-- Every probability mass of a `PMF` has real part at most `1`. -/
theorem pmf_toReal_le_one {α : Type*} (p : PMF α) (x : α) : (p x).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one x)

/-- Expectation of a real-valued function under a finite `PMF`. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

/-- Variance of a real-valued function under a finite `PMF`. -/
@[expose] noncomputable def pmfVar {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  pmfExpect p (fun x ↦ (f x - pmfExpect p f) ^ 2)

/-- The `ℓ₁`-distance `∑ x, |p(x) - q(x)|` between two `PMF`s on a finite type. -/
@[expose] noncomputable def pmfL1Dist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ x, |(p x).toReal - (q x).toReal|

/-- Total variation distance `(1 / 2) * ∑ x, |p(x) - q(x)|` between two `PMF`s on a finite type. -/
@[expose] noncomputable def pmfTVDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  pmfL1Dist p q / 2

section PMFHelpers

variable {α : Type*} [Fintype α]

/-- Sum formula for expectation under a finite `PMF`. -/
theorem pmfExpect_eq_sum (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ x, (p x).toReal * f x := rfl

/-- Sum-of-squares formula for variance under a finite `PMF`. -/
theorem pmfVar_eq_expect_sq_sub_mean (p : PMF α) (f : α → ℝ) :
    pmfVar p f = pmfExpect p (fun x ↦ (f x - pmfExpect p f) ^ 2) := rfl

/-- Coordinate sum formula for the `ℓ₁`-distance between two finite `PMF`s. -/
theorem pmfL1Dist_eq_sum (p q : PMF α) :
    pmfL1Dist p q = ∑ x, |(p x).toReal - (q x).toReal| := rfl

/-- Total variation distance is half of the `ℓ₁`-distance. -/
theorem pmfTVDist_eq_half_l1 (p q : PMF α) :
    pmfTVDist p q = pmfL1Dist p q / 2 := rfl

/-- The `ℓ₁`-distance from a `PMF` to itself is zero. -/
@[simp]
theorem pmfL1Dist_self (p : PMF α) : pmfL1Dist p p = 0 := by
  simp [pmfL1Dist]

/-- Sum of real-valued probability masses of a `PMF` on a finite type equals `1`. -/
theorem pmf_sum_toReal_eq_one (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have htsum : ∑' x, p x = 1 := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Expectation of a constant function is that constant. -/
@[simp]
theorem pmfExpect_const (p : PMF α) (c : ℝ) : pmfExpect p (fun _ ↦ c) = c := by
  simp [pmfExpect, ← Finset.sum_mul, pmf_sum_toReal_eq_one]

/-- Expectation of a sum is the sum of expectations. -/
theorem pmfExpect_add (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun x ↦ f x + g x) = pmfExpect p f + pmfExpect p g := by
  simp [pmfExpect, mul_add, Finset.sum_add_distrib]

/-- Expectation of a difference is the difference of expectations. -/
theorem pmfExpect_sub (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun x ↦ f x - g x) = pmfExpect p f - pmfExpect p g := by
  simp [pmfExpect, mul_sub, Finset.sum_sub_distrib]

/-- Expectation of a scalar multiple pulls out the scalar. -/
theorem pmfExpect_const_mul (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun x ↦ c * f x) = c * pmfExpect p f := by
  simp [pmfExpect, Finset.mul_sum, mul_left_comm]

/-- Expectation is monotone. -/
@[gcongr]
theorem pmfExpect_mono (p : PMF α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    pmfExpect p f ≤ pmfExpect p g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (pmf_toReal_nonneg p x)

/-- Expectation of a nonnegative function is nonnegative. -/
theorem pmfExpect_nonneg (p : PMF α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ pmfExpect p f := by
  simpa using pmfExpect_mono p hf

/-- Expectation of a bounded function satisfies the same upper bound. -/
theorem pmfExpect_le_const (p : PMF α) {f : α → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) :
    pmfExpect p f ≤ c := by
  simpa using pmfExpect_mono p hf

/-- Expectation under `PMF.pure` evaluates at the point. -/
@[simp]
theorem pmfExpect_pure (a : α) (f : α → ℝ) : pmfExpect (PMF.pure a) f = f a := by
  classical
  rw [pmfExpect, Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x _ hne; simp [PMF.pure_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- Expectation under `PMF.bind` is iterated expectation. -/
theorem pmfExpect_bind {β : Type*} [Fintype β] (p : PMF α) (k : α → PMF β) (f : β → ℝ) :
    pmfExpect (p.bind k) f = pmfExpect p (fun a ↦ pmfExpect (k a) f) :=
  Cslib.Probability.PMF.sum_bind_mul p k f

/-- Expectation under `PMF.map` composes with the mapped function. -/
theorem pmfExpect_map {β : Type*} [Fintype β] (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (p.map g) f = pmfExpect p (fun a ↦ f (g a)) :=
  Cslib.Probability.PMF.sum_map_mul p g f

/-- Variance is nonnegative. -/
theorem pmfVar_nonneg (p : PMF α) (f : α → ℝ) : 0 ≤ pmfVar p f :=
  pmfExpect_nonneg p fun _ ↦ sq_nonneg _

/-- Variance equals second moment minus squared mean. -/
theorem pmfVar_eq_expect_sq_sub_sq (p : PMF α) (f : α → ℝ) :
    pmfVar p f = pmfExpect p (fun x ↦ f x ^ 2) - (pmfExpect p f) ^ 2 := by
  have h1 : (fun x ↦ (f x - pmfExpect p f) ^ 2) =
      fun x ↦ f x ^ 2 - (2 * pmfExpect p f) * f x + (pmfExpect p f) ^ 2 := by
    ext x; ring
  rw [pmfVar, h1, pmfExpect_add, pmfExpect_sub, pmfExpect_const_mul, pmfExpect_const]
  ring

/-- Variance of a function bounded in `[0, b]` is at most `b * E[f]`. -/
theorem pmfVar_le_mul_expect (p : PMF α) {f : α → ℝ} {b : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b) :
    pmfVar p f ≤ b * pmfExpect p f := by
  rw [pmfVar_eq_expect_sq_sub_sq]
  have hsq : pmfExpect p (fun x ↦ f x ^ 2) ≤ b * pmfExpect p f := by
    rw [← pmfExpect_const_mul]
    refine pmfExpect_mono p fun x ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hfb x) (hf0 x)
  linarith [sq_nonneg (pmfExpect p f)]

/-- Variance of a function bounded in `[0, b]` is at most `b ^ 2`. -/
theorem pmfVar_le_sq (p : PMF α) {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b) :
    pmfVar p f ≤ b ^ 2 := by
  calc
    pmfVar p f ≤ b * pmfExpect p f := pmfVar_le_mul_expect p hf0 hfb
    _ ≤ b * b := mul_le_mul_of_nonneg_left (pmfExpect_le_const p hfb) hb
    _ = b ^ 2 := (sq b).symm

/-- Variance is invariant under additive constant shifts. -/
theorem pmfVar_add_const (p : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfVar p (fun x ↦ f x + c) = pmfVar p f := by
  simp only [pmfVar, pmfExpect_add, pmfExpect_const]
  congr 1; ext x; ring

/-- The `ℓ₁`-distance is nonnegative. -/
theorem pmfL1Dist_nonneg (p q : PMF α) : 0 ≤ pmfL1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ₁`-distance is symmetric. -/
theorem pmfL1Dist_comm (p q : PMF α) : pmfL1Dist p q = pmfL1Dist q p := by
  simp [pmfL1Dist, abs_sub_comm]

/-- The `ℓ₁`-distance satisfies the triangle inequality. -/
theorem pmfL1Dist_triangle (p q r : PMF α) :
    pmfL1Dist p r ≤ pmfL1Dist p q + pmfL1Dist q r := by
  rw [pmfL1Dist, pmfL1Dist, pmfL1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_sub_le _ _ _

/-- The `ℓ₁`-distance between any two `PMF`s is at most `2`. -/
theorem pmfL1Dist_le_two (p q : PMF α) : pmfL1Dist p q ≤ 2 := by
  calc
    pmfL1Dist p q ≤ ∑ x, ((p x).toReal + (q x).toReal) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc
        |(p x).toReal - (q x).toReal| ≤ |(p x).toReal| + |(q x).toReal| := abs_sub _ _
        _ = (p x).toReal + (q x).toReal := by
          rw [abs_of_nonneg (pmf_toReal_nonneg p x), abs_of_nonneg (pmf_toReal_nonneg q x)]
    _ = (∑ x, (p x).toReal) + ∑ x, (q x).toReal := Finset.sum_add_distrib
    _ = 2 := by rw [pmf_sum_toReal_eq_one, pmf_sum_toReal_eq_one]; norm_num

/-- Total variation distance is nonnegative. -/
theorem pmfTVDist_nonneg (p q : PMF α) : 0 ≤ pmfTVDist p q :=
  div_nonneg (pmfL1Dist_nonneg p q) (by norm_num)

/-- Total variation distance is symmetric. -/
theorem pmfTVDist_comm (p q : PMF α) : pmfTVDist p q = pmfTVDist q p := by
  simp [pmfTVDist, pmfL1Dist_comm]

/-- Total variation distance is at most `1`. -/
theorem pmfTVDist_le_one (p q : PMF α) : pmfTVDist p q ≤ 1 := by
  rw [pmfTVDist]; linarith [pmfL1Dist_le_two p q]

/-- Hölder's inequality for expectation difference in terms of `ℓ₁`-distance. -/
theorem abs_pmfExpect_sub_le_l1 (p q : PMF α) (f : α → ℝ) {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) :
    |pmfExpect p f - pmfExpect q f| ≤ pmfL1Dist p q * B := by
  have hrew : pmfExpect p f - pmfExpect q f =
      ∑ x, ((p x).toReal - (q x).toReal) * f x := by
    simp [pmfExpect, ← Finset.sum_sub_distrib, sub_mul]
  rw [hrew, pmfL1Dist, Finset.sum_mul]
  calc
    |∑ x, ((p x).toReal - (q x).toReal) * f x|
        ≤ ∑ x, |((p x).toReal - (q x).toReal) * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |(p x).toReal - (q x).toReal| * |f x| := by simp [abs_mul]
    _ ≤ ∑ x, |(p x).toReal - (q x).toReal| * B :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

/-- Sharp TV bound for expectation difference of a function valued in `[0, B]`. -/
theorem abs_pmfExpect_sub_le_tv_of_mem_Icc (p q : PMF α) (f : α → ℝ) {B : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
    |pmfExpect p f - pmfExpect q f| ≤ pmfTVDist p q * B := by
  have hshift : pmfExpect p f - pmfExpect q f =
      pmfExpect p (fun x ↦ f x - B / 2) - pmfExpect q (fun x ↦ f x - B / 2) := by
    simp [pmfExpect_sub, pmfExpect_const]
  rw [hshift, pmfTVDist]
  have hbd : ∀ x, |f x - B / 2| ≤ B / 2 := fun x ↦
    abs_le.mpr ⟨by linarith [hf0 x], by linarith [hfB x]⟩
  calc
    |pmfExpect p (fun x ↦ f x - B / 2) - pmfExpect q (fun x ↦ f x - B / 2)|
        ≤ pmfL1Dist p q * (B / 2) := abs_pmfExpect_sub_le_l1 p q _ hbd
    _ = pmfL1Dist p q / 2 * B := by ring

/-- Sharp TV bound for expectation difference of a function bounded in `[-B, B]`. -/
theorem abs_pmfExpect_sub_le_two_mul_tv (p q : PMF α) (f : α → ℝ) {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) :
    |pmfExpect p f - pmfExpect q f| ≤ 2 * pmfTVDist p q * B := by
  rw [pmfTVDist]
  linarith [abs_pmfExpect_sub_le_l1 p q f hf]

/-- Convex mixture `(1 - ε) p + ε q` of two `PMF`s on a finite type for `ε ∈ [0, 1]`. -/
noncomputable def pmfMixture (p q : PMF α) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : PMF α :=
  ⟨fun x ↦ ENNReal.ofReal (1 - ε) * p x + ENNReal.ofReal ε * q x, by
    have hsum : ∑ x : α, (ENNReal.ofReal (1 - ε) * p x + ENNReal.ofReal ε * q x) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hp : ∑ x : α, p x = 1 := by simpa [tsum_fintype] using p.tsum_coe
      have hq : ∑ x : α, q x = 1 := by simpa [tsum_fintype] using q.tsum_coe
      rw [hp, hq, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]
      simp
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise real probability mass of `pmfMixture`. -/
theorem pmfMixture_toReal (p q : PMF α) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : α) :
    (pmfMixture p q ε h0 h1 x).toReal = (1 - ε) * (p x).toReal + ε * (q x).toReal := by
  change (ENNReal.ofReal (1 - ε) * p x + ENNReal.ofReal ε * q x).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal h0]

end PMFHelpers

/-! ### Finite-Horizon Tabular MDPs -/

/-- A finite-horizon non-homogeneous tabular Markov Decision Process
`M = (S, A, H, {P_h}_{h ∈ Fin H}, {r_h}_{h ∈ Fin H})` with deterministic rewards in `[0, 1]`. -/
@[ext]
structure EpisodicMDP (S A : Type*) [Fintype S] [Fintype A] (H : ℕ) where
  /-- Step-dependent transition kernel `P_h(· | s, a)`. -/
  kernel : Fin H → S → A → PMF S
  /-- Step-dependent deterministic reward `r_h(s, a)`. -/
  reward : Fin H → S → A → ℝ
  /-- Rewards are nonnegative. -/
  reward_nonneg : ∀ h s a, 0 ≤ reward h s a
  /-- Rewards are at most `1`. -/
  reward_le_one : ∀ h s a, reward h s a ≤ 1

/-- A deterministic non-stationary policy `π_h : S → A` for `h ∈ Fin H`. -/
abbrev Policy (S A : Type*) (H : ℕ) : Type _ := Fin H → S → A

namespace EpisodicMDP

variable {S A : Type*} [Fintype S] [Fintype A] {H : ℕ}

/-- Backward recursion computing the value function at remaining horizon `d ≤ H`. -/
noncomputable def valueFuncAux (M : EpisodicMDP S A H) (π : Policy S A H) :
    (d : ℕ) → d ≤ H → S → ℝ
  | 0, _, _ => 0
  | d + 1, hd, s =>
    let step : Fin H := ⟨H - (d + 1), by omega⟩
    M.reward step s (π step s) +
      pmfExpect (M.kernel step s (π step s)) (valueFuncAux M π d (by omega))

/-- Value function `V_h^π(s)` at step `h : Fin (H + 1)` (`h = Fin.last H` is terminal `0`). -/
noncomputable def valueFunc (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin (H + 1)) (s : S) : ℝ :=
  M.valueFuncAux π (H - h.1) (Nat.sub_le H h.1) s

/-- Q-function `Q_h^π(s, a)` at step `h : Fin H`. -/
noncomputable def qFunc (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  M.reward h s a + pmfExpect (M.kernel h s a) (M.valueFunc π h.succ)

/-- Terminal value function vanishes: `V_{H+1}^π(s) = 0`. -/
@[simp]
theorem valueFunc_last (M : EpisodicMDP S A H) (π : Policy S A H) (s : S) :
    M.valueFunc π (Fin.last H) s = 0 := by
  simp [valueFunc, valueFuncAux]

/-- Bellman equation for `Q_h^π(s, a)` (Eq. (2), first line). -/
theorem qFunc_eq_bellman (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) (a : A) :
    M.qFunc π h s a = M.reward h s a + pmfExpect (M.kernel h s a) (M.valueFunc π h.succ) := by
  rfl

private theorem valueFuncAux_congr (M : EpisodicMDP S A H) (π : Policy S A H)
    {d₁ d₂ : ℕ} (h1 : d₁ ≤ H) (h2 : d₂ ≤ H) (heq : d₁ = d₂) (s : S) :
    M.valueFuncAux π d₁ h1 s = M.valueFuncAux π d₂ h2 s := by
  subst heq; rfl

/-- Bellman equation for `V_h^π(s)` (Eq. (2), second line): `V_h^π(s) = Q_h^π(s, π_h(s))`. -/
theorem valueFunc_castSucc (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) :
    M.valueFunc π h.castSucc s = M.qFunc π h s (π h s) := by
  unfold valueFunc qFunc
  have hsub : H - h.castSucc.1 = (H - (h.1 + 1)) + 1 := by
    rw [Fin.val_castSucc]; omega
  rw [M.valueFuncAux_congr π (Nat.sub_le H h.castSucc.1) (by omega) hsub s]
  unfold valueFuncAux
  have hfin : (⟨H - (H - (h.1 + 1) + 1), by omega⟩ : Fin H) = h := by ext; simp; omega
  simp only [hfin]
  rfl

/-- Backward recursion computing the optimal value function at remaining horizon `d ≤ H`. -/
noncomputable def optValueFuncAux [Nonempty A] (M : EpisodicMDP S A H) :
    (d : ℕ) → d ≤ H → S → ℝ
  | 0, _, _ => 0
  | d + 1, hd, s =>
    let step : Fin H := ⟨H - (d + 1), by omega⟩
    Finset.univ.sup' Finset.univ_nonempty fun a ↦
      M.reward step s a + pmfExpect (M.kernel step s a) (optValueFuncAux M d (by omega))

/-- Optimal value function `V_h^⋆(s)` at step `h : Fin (H + 1)`. -/
noncomputable def optValueFunc [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin (H + 1)) (s : S) : ℝ :=
  M.optValueFuncAux (H - h.1) (Nat.sub_le H h.1) s

/-- Optimal Q-function `Q_h^⋆(s, a)` at step `h : Fin H`. -/
noncomputable def optQFunc [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  M.reward h s a + pmfExpect (M.kernel h s a) (M.optValueFunc h.succ)

/-- Terminal optimal value function vanishes: `V_{H+1}^⋆(s) = 0`. -/
@[simp]
theorem optValueFunc_last [Nonempty A] (M : EpisodicMDP S A H) (s : S) :
    M.optValueFunc (Fin.last H) s = 0 := by
  simp [optValueFunc, optValueFuncAux]

/-- Bellman optimality equation for `Q_h^⋆` (Eq. (3), first line). -/
theorem optQFunc_eq_bellman [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (s : S) (a : A) :
    M.optQFunc h s a = M.reward h s a + pmfExpect (M.kernel h s a) (M.optValueFunc h.succ) := by
  rfl

private theorem optValueFuncAux_congr [Nonempty A] (M : EpisodicMDP S A H)
    {d₁ d₂ : ℕ} (h1 : d₁ ≤ H) (h2 : d₂ ≤ H) (heq : d₁ = d₂) (s : S) :
    M.optValueFuncAux d₁ h1 s = M.optValueFuncAux d₂ h2 s := by
  subst heq; rfl

/-- Bellman optimality equation for `V_h^⋆` (Eq. (3), second line). -/
theorem optValueFunc_castSucc [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (s : S) :
    M.optValueFunc h.castSucc s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ M.optQFunc h s a) := by
  unfold optValueFunc optQFunc
  have hsub : H - h.castSucc.1 = (H - (h.1 + 1)) + 1 := by
    rw [Fin.val_castSucc]; omega
  rw [M.optValueFuncAux_congr (Nat.sub_le H h.castSucc.1) (by omega) hsub s]
  unfold optValueFuncAux
  have hfin : (⟨H - (H - (h.1 + 1) + 1), by omega⟩ : Fin H) = h := by ext; simp; omega
  simp only [hfin]
  rfl

/-- Any policy's value function is in `[0, d]` at remaining horizon `d ≤ H`. -/
theorem valueFuncAux_bounds (M : EpisodicMDP S A H) (π : Policy S A H) :
    ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      0 ≤ M.valueFuncAux π d hd s ∧ M.valueFuncAux π d hd s ≤ d := by
  intro d
  induction d with
  | zero => intro _ s; simp [valueFuncAux]
  | succ d ih =>
    intro hd s
    unfold valueFuncAux
    have hih := ih (by omega)
    constructor
    · exact add_nonneg (M.reward_nonneg _ _ _) (pmfExpect_nonneg _ fun x ↦ (hih x).1)
    · calc
        M.reward _ s _ + pmfExpect _ _ ≤ 1 + (d : ℝ) :=
          add_le_add (M.reward_le_one _ _ _) (pmfExpect_le_const _ fun x ↦ (hih x).2)
        _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Value function is nonnegative. -/
theorem valueFunc_nonneg (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin (H + 1)) (s : S) : 0 ≤ M.valueFunc π h s :=
  (M.valueFuncAux_bounds π (H - h.1) (Nat.sub_le H h.1) s).1

/-- Value function is bounded above by `H`. -/
theorem valueFunc_le_horizon (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin (H + 1)) (s : S) : M.valueFunc π h s ≤ (H : ℝ) := by
  calc
    M.valueFunc π h s ≤ ((H - h.1 : ℕ) : ℝ) :=
      (M.valueFuncAux_bounds π (H - h.1) (Nat.sub_le H h.1) s).2
    _ ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h.1

/-- Optimal value function bounds `0 ≤ V_h^⋆(s) ≤ d` at remaining horizon `d ≤ H`. -/
theorem optValueFuncAux_bounds [Nonempty A] (M : EpisodicMDP S A H) :
    ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      0 ≤ M.optValueFuncAux d hd s ∧ M.optValueFuncAux d hd s ≤ d := by
  intro d
  induction d with
  | zero => intro _ s; simp [optValueFuncAux]
  | succ d ih =>
    intro hd s
    unfold optValueFuncAux
    have hih := ih (by omega)
    obtain ⟨a0⟩ := ‹Nonempty A›
    constructor
    · exact le_trans
        (add_nonneg (M.reward_nonneg _ s a0) (pmfExpect_nonneg _ fun x ↦ (hih x).1))
        (Finset.le_sup' (f := fun a ↦ M.reward ⟨H - (d + 1), by omega⟩ s a +
          pmfExpect (M.kernel ⟨H - (d + 1), by omega⟩ s a) (M.optValueFuncAux d (by omega)))
          (Finset.mem_univ a0))
    · refine Finset.sup'_le _ _ fun a _ ↦ ?_
      calc
        M.reward _ s a + pmfExpect _ _ ≤ 1 + (d : ℝ) :=
          add_le_add (M.reward_le_one _ s a) (pmfExpect_le_const _ fun x ↦ (hih x).2)
        _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Optimal value function is nonnegative. -/
theorem optValueFunc_nonneg [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin (H + 1)) (s : S) : 0 ≤ M.optValueFunc h s :=
  (M.optValueFuncAux_bounds (H - h.1) (Nat.sub_le H h.1) s).1

/-- Optimal value function is bounded above by `H`. -/
theorem optValueFunc_le_horizon [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin (H + 1)) (s : S) : M.optValueFunc h s ≤ (H : ℝ) := by
  calc
    M.optValueFunc h s ≤ ((H - h.1 : ℕ) : ℝ) :=
      (M.optValueFuncAux_bounds (H - h.1) (Nat.sub_le H h.1) s).2
    _ ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h.1

/-- Optimal Q-function is bounded above by `H`. -/
theorem optQFunc_le_horizon [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (s : S) (a : A) : M.optQFunc h s a ≤ (H : ℝ) := by
  rw [optQFunc_eq_bellman]
  have hbd : ∀ s', M.optValueFunc h.succ s' ≤ ((H - (h.1 + 1) : ℕ) : ℝ) := fun s' ↦
    (M.optValueFuncAux_bounds (H - (h.1 + 1)) (Nat.sub_le H _) s').2
  calc
    M.reward h s a + pmfExpect (M.kernel h s a) (M.optValueFunc h.succ)
        ≤ 1 + ((H - (h.1 + 1) : ℕ) : ℝ) :=
      add_le_add (M.reward_le_one h s a) (pmfExpect_le_const _ hbd)
    _ ≤ (H : ℝ) := by
      have : 1 + (H - (h.1 + 1)) ≤ H := by omega
      exact_mod_cast this

/-- Every policy's value function is dominated by the optimal value function. -/
theorem valueFunc_le_optValueFunc [Nonempty A] (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin (H + 1)) (s : S) : M.valueFunc π h s ≤ M.optValueFunc h s := by
  have haux : ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      M.valueFuncAux π d hd s ≤ M.optValueFuncAux d hd s := by
    intro d
    induction d with
    | zero => intro _ s; simp [valueFuncAux, optValueFuncAux]
    | succ d ih =>
      intro hd s
      unfold valueFuncAux optValueFuncAux
      refine le_trans ?_ (Finset.le_sup' (f := fun a ↦
        M.reward ⟨H - (d + 1), by omega⟩ s a +
          pmfExpect (M.kernel ⟨H - (d + 1), by omega⟩ s a) (M.optValueFuncAux d (by omega)))
        (Finset.mem_univ (π ⟨H - (d + 1), by omega⟩ s)))
      exact add_le_add le_rfl (pmfExpect_mono _ fun x ↦ ih (by omega) x)
  exact haux (H - h.1) (Nat.sub_le H h.1) s

/-- Existence of a deterministic optimal policy attaining `optValueFunc` at all steps and states. -/
theorem exists_opt_policy [Nonempty A] (M : EpisodicMDP S A H) :
    ∃ π : Policy S A H, ∀ (h : Fin (H + 1)) (s : S), M.valueFunc π h s = M.optValueFunc h s := by
  classical
  have hchoice : ∀ (h : Fin H) (s : S), ∃ a : A,
      M.optQFunc h s a = Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ M.optQFunc h s a') := by
    intro h s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' ↦ M.optQFunc h s a')
    exact ⟨a, ha.symm⟩
  let π : Policy S A H := fun h s ↦ (hchoice h s).choose
  refine ⟨π, ?_⟩
  have haux : ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      M.valueFuncAux π d hd s = M.optValueFuncAux d hd s := by
    intro d
    induction d with
    | zero => intro _ s; simp [valueFuncAux, optValueFuncAux]
    | succ d ih =>
      intro hd s
      let step : Fin H := ⟨H - (d + 1), by omega⟩
      have heq_fn : M.valueFuncAux π d (by omega) = M.optValueFuncAux d (by omega) :=
        funext fun x ↦ ih (by omega) x
      have hspec := (hchoice step s).choose_spec
      have hv : M.optValueFunc step.succ = M.optValueFuncAux d (by omega) := by
        ext x
        unfold optValueFunc
        exact M.optValueFuncAux_congr _ _ (by simp [step]; omega) x
      unfold valueFuncAux optValueFuncAux
      rw [heq_fn]
      change M.reward step s (π step s) +
          pmfExpect (M.kernel step s (π step s)) (M.optValueFuncAux d (by omega)) =
        Finset.univ.sup' Finset.univ_nonempty fun a ↦
          M.reward step s a + pmfExpect (M.kernel step s a) (M.optValueFuncAux d (by omega))
      rw [← hv]
      exact hspec
  intro h s
  exact haux (H - h.1) (Nat.sub_le H h.1) s

/-! ### Trajectory Distribution, Occupancy Measures, and Bellman Variance -/

/-- State distribution at step `h : Fin (H + 1)` when starting from `s₀` and following `π`. -/
noncomputable def stateDist (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    (h : Fin (H + 1)) → PMF S
  | ⟨0, _⟩ => PMF.pure s₀
  | ⟨k + 1, hk⟩ =>
    (M.stateDist π s₀ ⟨k, by omega⟩).bind fun s ↦ M.kernel ⟨k, by omega⟩ s (π ⟨k, by omega⟩ s)

/-- State distribution at step `0` is Dirac at `s₀`. -/
@[simp]
theorem stateDist_zero (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    M.stateDist π s₀ 0 = PMF.pure s₀ := by
  change M.stateDist π s₀ ⟨0, Nat.zero_lt_succ H⟩ = PMF.pure s₀
  rw [stateDist]

/-- One-step Markov recursion for `stateDist`. -/
theorem stateDist_succ (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) (h : Fin H) :
    M.stateDist π s₀ h.succ =
      (M.stateDist π s₀ h.castSucc).bind fun s ↦ M.kernel h s (π h s) := by
  change M.stateDist π s₀ ⟨h.1 + 1, by omega⟩ =
    (M.stateDist π s₀ h.castSucc).bind fun s ↦ M.kernel h s (π h s)
  rw [stateDist]
  rfl

/-- State-action occupancy measure `d_{s₀, h}^π(s, a)` under deterministic policy `π`. -/
noncomputable def occMeasure (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (s : S) (a : A) : ℝ := by
  classical
  exact if a = π h s then (M.stateDist π s₀ h.castSucc s).toReal else 0

/-- Characterization of `occMeasure` on a chosen action `a = π_h(s)`. -/
theorem occMeasure_eq_of_eq (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (s : S) (a : A) (ha : a = π h s) :
    M.occMeasure π s₀ h s a = (M.stateDist π s₀ h.castSucc s).toReal := by
  unfold occMeasure; simp [ha]

/-- Characterization of `occMeasure` on a non-chosen action `a ≠ π_h(s)`. -/
theorem occMeasure_eq_zero_of_ne (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (s : S) (a : A) (ha : a ≠ π h s) :
    M.occMeasure π s₀ h s a = 0 := by
  unfold occMeasure; simp [ha]

/-- Two MDPs with identical transition kernels have identical state distributions. -/
theorem stateDist_congr_kernel {M₁ M₂ : EpisodicMDP S A H} (hk : M₁.kernel = M₂.kernel)
    (π : Policy S A H) (s₀ : S) (h : Fin (H + 1)) :
    M₁.stateDist π s₀ h = M₂.stateDist π s₀ h := by
  cases h with
  | mk n hn =>
    induction n with
    | zero =>
      change M₁.stateDist π s₀ 0 = M₂.stateDist π s₀ 0
      simp [stateDist_zero]
    | succ m ih =>
      let hm : Fin H := ⟨m, by omega⟩
      have h1 : (⟨m + 1, hn⟩ : Fin (H + 1)) = hm.succ := rfl
      have hcast : hm.castSucc = ⟨m, by omega⟩ := rfl
      rw [h1, stateDist_succ, stateDist_succ, hcast, ih (by omega), hk]

/-- Occupancy measure is nonnegative. -/
theorem occMeasure_nonneg (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (s : S) (a : A) : 0 ≤ M.occMeasure π s₀ h s a := by
  unfold occMeasure
  split_ifs
  · exact pmf_toReal_nonneg _ _
  · exact le_rfl

/-- Occupancy measure is at most `1`. -/
theorem occMeasure_le_one (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (s : S) (a : A) : M.occMeasure π s₀ h s a ≤ 1 := by
  unfold occMeasure
  split_ifs
  · exact pmf_toReal_le_one _ _
  · exact zero_le_one

/-- Summing `f(s, a)` against `occMeasure` equals expectation of `f(s, π_h(s))` under
`stateDist`. -/
theorem sum_occMeasure_mul (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (f : S → A → ℝ) :
    ∑ s, ∑ a, M.occMeasure π s₀ h s a * f s a =
      pmfExpect (M.stateDist π s₀ h.castSucc) (fun s ↦ f s (π h s)) := by
  simp only [occMeasure, pmfExpect]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (π h s)]
  · simp
  · intro a _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Forward trajectory prefix distribution over `Fin k → S` for `k ≤ H`. -/
noncomputable def trajPrefixPMF (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    (k : ℕ) → k ≤ H → PMF (Fin k → S)
  | 0, _ => PMF.pure Fin.elim0
  | 1, _ => PMF.pure (fun _ ↦ s₀)
  | k + 2, hk =>
    (M.trajPrefixPMF π s₀ (k + 1) (by omega)).bind fun τ ↦
      (M.kernel ⟨k, by omega⟩ (τ ⟨k, by omega⟩) (π ⟨k, by omega⟩ (τ ⟨k, by omega⟩))).map
        fun sNext ↦ Fin.snoc τ sNext

/-- Full horizon trajectory distribution over `Fin H → S` starting from `s₀`. -/
noncomputable def trajPMF (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    PMF (Fin H → S) :=
  M.trajPrefixPMF π s₀ H le_rfl

/-- Marginal distribution of coordinate `h` under `trajPrefixPMF` equals `stateDist`. -/
theorem trajPrefixPMF_map_eval (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    ∀ (k : ℕ) (hk : k ≤ H) (j : Fin k),
      (M.trajPrefixPMF π s₀ k hk).map (fun τ ↦ τ j) =
        M.stateDist π s₀ ⟨j.1, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _ j; exact Fin.elim0 j
  | succ k ih =>
    cases k with
    | zero =>
      intro _ j
      have hj : j = ⟨0, by omega⟩ := by ext; omega
      subst hj
      simp [trajPrefixPMF]
    | succ m =>
      intro hk j
      simp only [trajPrefixPMF, PMF.map_bind, PMF.map_comp]
      by_cases hlast : j.1 < m + 1
      · have hconst : ∀ (τ : Fin (m + 1) → S) (sNext : S),
            Fin.snoc (α := fun _ ↦ S) τ sNext j = τ ⟨j.1, hlast⟩ := fun τ sNext ↦ by
          simp [Fin.snoc, hlast, Fin.castLT]
        have hstep : (fun τ : Fin (m + 1) → S ↦
            (M.kernel ⟨m, by omega⟩ (τ ⟨m, by omega⟩)
              (π ⟨m, by omega⟩ (τ ⟨m, by omega⟩))).map
              ((fun τ' : Fin (m + 2) → S ↦ τ' j) ∘ Fin.snoc (α := fun _ ↦ S) τ)) =
            fun τ ↦ PMF.pure (τ ⟨j.1, hlast⟩) := by
          ext τ s
          have hfn : ((fun τ' : Fin (m + 2) → S ↦ τ' j) ∘ Fin.snoc (α := fun _ ↦ S) τ) =
              Function.const S (τ ⟨j.1, hlast⟩) := funext fun sNext ↦ hconst τ sNext
          rw [hfn, PMF.map_const]
        rw [hstep]
        exact ih (by omega) ⟨j.1, hlast⟩
      · have hj : j = Fin.last (m + 1) := by ext; simp; omega
        subst hj
        have hstep : (fun τ : Fin (m + 1) → S ↦
            (M.kernel ⟨m, by omega⟩ (τ ⟨m, by omega⟩)
              (π ⟨m, by omega⟩ (τ ⟨m, by omega⟩))).map
              ((fun τ' : Fin (m + 2) → S ↦ τ' (Fin.last (m + 1))) ∘
                Fin.snoc (α := fun _ ↦ S) τ)) =
            fun τ ↦ M.kernel ⟨m, by omega⟩ (τ ⟨m, by omega⟩)
              (π ⟨m, by omega⟩ (τ ⟨m, by omega⟩)) := by
          ext τ s
          have hfn : ((fun τ' : Fin (m + 2) → S ↦ τ' (Fin.last (m + 1))) ∘
              Fin.snoc (α := fun _ ↦ S) τ) = id := funext fun s' ↦ by simp
          rw [hfn, PMF.map_id]
        rw [hstep]
        have hih := ih (by omega) ⟨m, by omega⟩
        have hbind : (M.trajPrefixPMF π s₀ (m + 1) (by omega)).bind
            (fun τ ↦ M.kernel ⟨m, by omega⟩ (τ ⟨m, by omega⟩)
              (π ⟨m, by omega⟩ (τ ⟨m, by omega⟩))) =
            ((M.trajPrefixPMF π s₀ (m + 1) (by omega)).map fun τ ↦ τ ⟨m, by omega⟩).bind
              (fun s ↦ M.kernel ⟨m, by omega⟩ s (π ⟨m, by omega⟩ s)) := by
          rw [PMF.bind_map]; rfl
        rw [hbind, hih]
        simp [stateDist]

/-- Marginal of `trajPMF` at step `h : Fin H` equals `stateDist π s₀ h.castSucc`. -/
theorem trajPMF_map_eval (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) (h : Fin H) :
    (M.trajPMF π s₀).map (fun τ ↦ τ h) = M.stateDist π s₀ h.castSucc :=
  M.trajPrefixPMF_map_eval π s₀ H le_rfl h

/-- Telescoping helper: for any step-indexed `f : Fin (H + 1) → S → ℝ` and
`g : Fin H → S → ℝ` satisfying `f h.castSucc s = g h s + E_{P_h}[f h.succ]` and
`f (Fin.last H) = 0`, we have `f 0 s₀ = ∑_h E_{stateDist h}[g h]`. -/
theorem telescope_stateDist (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    (f : Fin (H + 1) → S → ℝ) (g : Fin H → S → ℝ)
    (hlast : ∀ s, f (Fin.last H) s = 0)
    (hrec : ∀ (h : Fin H) (s : S),
      f h.castSucc s = g h s + pmfExpect (M.kernel h s (π h s)) (f h.succ)) :
    f 0 s₀ = ∑ h : Fin H, pmfExpect (M.stateDist π s₀ h.castSucc) (g h) := by
  have htel : ∀ (k : ℕ) (hk : k ≤ H),
      f 0 s₀ =
        (∑ h : Fin H, if h.1 < k then
            pmfExpect (M.stateDist π s₀ h.castSucc) (g h) else 0) +
          pmfExpect (M.stateDist π s₀ ⟨k, by omega⟩) (f ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      let hfin : Fin H := ⟨k, by omega⟩
      have hcast : (⟨k, by omega⟩ : Fin (H + 1)) = hfin.castSucc := rfl
      have hsucc : (⟨k + 1, by omega⟩ : Fin (H + 1)) = hfin.succ := rfl
      have hstep :
          pmfExpect (M.stateDist π s₀ hfin.castSucc) (f hfin.castSucc) =
            pmfExpect (M.stateDist π s₀ hfin.castSucc) (g hfin) +
              pmfExpect (M.stateDist π s₀ hfin.succ) (f hfin.succ) := by
        have hv : f hfin.castSucc =
            fun s ↦ g hfin s + pmfExpect (M.kernel hfin s (π hfin s)) (f hfin.succ) :=
          funext fun s ↦ hrec hfin s
        rw [hv, pmfExpect_add, stateDist_succ, pmfExpect_bind]
      rw [hcast, hsucc, hstep]
      have hadd : ∀ h : Fin H,
          (if h.1 < k + 1 then pmfExpect (M.stateDist π s₀ h.castSucc) (g h) else 0) =
          (if h.1 < k then pmfExpect (M.stateDist π s₀ h.castSucc) (g h) else 0) +
          (if h = hfin then pmfExpect (M.stateDist π s₀ h.castSucc) (g h) else 0) := by
        intro h
        by_cases hlt : h.1 < k
        · have hne : h ≠ hfin := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl k hlt
          have hlt1 : h.1 < k + 1 := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : h = hfin
          · subst heq; simp [hfin]
          · have hnot : ¬ (h.1 < k + 1) := by
              intro h1; apply heq; ext; simp [hfin]; omega
            simp [hlt, heq, hnot]
      have hsplit :
          (∑ h : Fin H, if h.1 < k + 1 then
              pmfExpect (M.stateDist π s₀ h.castSucc) (g h) else 0) =
            (∑ h : Fin H, if h.1 < k then
              pmfExpect (M.stateDist π s₀ h.castSucc) (g h) else 0) +
            pmfExpect (M.stateDist π s₀ hfin.castSucc) (g hfin) := by
        simp_rw [hadd]
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      rw [hsplit]; ring
  have hH := htel H le_rfl
  have hlast_fin : (⟨H, by omega⟩ : Fin (H + 1)) = Fin.last H := rfl
  rw [hlast_fin] at hH
  have hf0 : pmfExpect (M.stateDist π s₀ (Fin.last H)) (f (Fin.last H)) = 0 := by
    simp [pmfExpect, hlast]
  rw [hf0, add_zero] at hH
  simpa using hH

/-- Value function at step `0` equals expected cumulative reward along `trajPMF` (Eq. (1)). -/
theorem valueFunc_zero_eq_trajExpect (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    M.valueFunc π 0 s₀ =
      pmfExpect (M.trajPMF π s₀) (fun τ ↦ ∑ h : Fin H, M.reward h (τ h) (π h (τ h))) := by
  have hsum :
      pmfExpect (M.trajPMF π s₀) (fun τ ↦ ∑ h : Fin H, M.reward h (τ h) (π h (τ h))) =
        ∑ h : Fin H, pmfExpect (M.stateDist π s₀ h.castSucc) (fun s ↦ M.reward h s (π h s)) := by
    simp only [pmfExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hm := M.trajPMF_map_eval π s₀ h
    have hex := pmfExpect_map (M.trajPMF π s₀) (fun τ ↦ τ h) (fun s ↦ M.reward h s (π h s))
    rw [hm] at hex
    exact hex.symm
  rw [hsum]
  exact M.telescope_stateDist π s₀ (M.valueFunc π) (fun h s ↦ M.reward h s (π h s))
    (M.valueFunc_last π) (fun h s ↦ by rw [M.valueFunc_castSucc, M.qFunc_eq_bellman])

/-! ### Bellman Variance Equations (Appendix E.1, Lemma E.3) -/

/-- Backward recursion for the Bellman variance function `σ V_h^π(s)` (Eq. (40)). -/
noncomputable def varValueFuncAux (M : EpisodicMDP S A H) (π : Policy S A H) :
    (d : ℕ) → d ≤ H → S → ℝ
  | 0, _, _ => 0
  | d + 1, hd, s =>
    let step : Fin H := ⟨H - (d + 1), by omega⟩
    pmfVar (M.kernel step s (π step s)) (M.valueFunc π step.succ) +
      pmfExpect (M.kernel step s (π step s)) (varValueFuncAux M π d (by omega))

/-- Bellman variance value function `σ V_h^π(s)` at step `h : Fin (H + 1)`. -/
noncomputable def varValueFunc (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin (H + 1)) (s : S) : ℝ :=
  M.varValueFuncAux π (H - h.1) (Nat.sub_le H h.1) s

/-- Bellman variance Q-function `σ Q_h^π(s, a)` at step `h : Fin H`. -/
noncomputable def varQFunc (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  pmfVar (M.kernel h s a) (M.valueFunc π h.succ) +
    pmfExpect (M.kernel h s a) (M.varValueFunc π h.succ)

/-- Terminal Bellman variance vanishes: `σ V_{H+1}^π(s) = 0`. -/
@[simp]
theorem varValueFunc_last (M : EpisodicMDP S A H) (π : Policy S A H) (s : S) :
    M.varValueFunc π (Fin.last H) s = 0 := by
  simp [varValueFunc, varValueFuncAux]

private theorem varValueFuncAux_congr (M : EpisodicMDP S A H) (π : Policy S A H)
    {d₁ d₂ : ℕ} (h1 : d₁ ≤ H) (h2 : d₂ ≤ H) (heq : d₁ = d₂) (s : S) :
    M.varValueFuncAux π d₁ h1 s = M.varValueFuncAux π d₂ h2 s := by
  subst heq; rfl

/-- Bellman equation for `σ Q_h^π(s, a)` (Eq. (40)). -/
theorem varQFunc_eq_bellman (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) (a : A) :
    M.varQFunc π h s a =
      pmfVar (M.kernel h s a) (M.valueFunc π h.succ) +
        pmfExpect (M.kernel h s a) (M.varValueFunc π h.succ) := by
  rfl

/-- Bellman equation for `σ V_h^π(s) = σ Q_h^π(s, π_h(s))`. -/
theorem varValueFunc_castSucc (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) :
    M.varValueFunc π h.castSucc s = M.varQFunc π h s (π h s) := by
  unfold varValueFunc varQFunc
  have hsub : H - h.castSucc.1 = (H - (h.1 + 1)) + 1 := by
    rw [Fin.val_castSucc]; omega
  rw [M.varValueFuncAux_congr π (Nat.sub_le H h.castSucc.1) (by omega) hsub s]
  unfold varValueFuncAux
  have hfin : (⟨H - (H - (h.1 + 1) + 1), by omega⟩ : Fin H) = h := by ext; simp; omega
  simp only [hfin]
  rfl

/-- Unrolled expression for `σ V_1^π(s₀)` in terms of occupancy measures (Appendix E.1). -/
theorem varValueFunc_zero_eq_sum_occMeasure (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    M.varValueFunc π 0 s₀ =
      ∑ h : Fin H, ∑ s, ∑ a,
        M.occMeasure π s₀ h s a * pmfVar (M.kernel h s a) (M.valueFunc π h.succ) := by
  simp_rw [M.sum_occMeasure_mul]
  exact M.telescope_stateDist π s₀ (M.varValueFunc π)
    (fun h s ↦ pmfVar (M.kernel h s (π h s)) (M.valueFunc π h.succ))
    (M.varValueFunc_last π)
    (fun h s ↦ by rw [M.varValueFunc_castSucc, varQFunc])

/-- Suffix trajectory distribution over `Fin d → S` starting from state `s` at step `H - d`. -/
noncomputable def suffixReturnPMF (M : EpisodicMDP S A H) (π : Policy S A H) :
    (d : ℕ) → d ≤ H → S → PMF (Fin d → S)
  | 0, _, _ => PMF.pure Fin.elim0
  | d + 1, hd, s =>
    let step : Fin H := ⟨H - (d + 1), by omega⟩
    (M.kernel step s (π step s)).bind fun sNext ↦
      (M.suffixReturnPMF π d (by omega) sNext).map fun τ ↦ Fin.cons s τ

/-- Suffix cumulative reward starting at remaining horizon `d ≤ H`. -/
def suffixReturn (M : EpisodicMDP S A H) (π : Policy S A H) (d : ℕ) (hd : d ≤ H)
    (τ : Fin d → S) : ℝ :=
  ∑ j : Fin d,
    let step : Fin H := ⟨H - d + j.1, by omega⟩
    M.reward step (τ j) (π step (τ j))

private theorem suffixReturn_cons (M : EpisodicMDP S A H) (π : Policy S A H)
    (d : ℕ) (hd : d + 1 ≤ H) (s : S) (τ : Fin d → S) :
    M.suffixReturn π (d + 1) hd (Fin.cons s τ) =
      M.reward ⟨H - (d + 1), by omega⟩ s (π ⟨H - (d + 1), by omega⟩ s) +
        M.suffixReturn π d (by omega) τ := by
  unfold suffixReturn
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (⟨H - (d + 1) + (j.1 + 1), by omega⟩ : Fin H) =
      ⟨H - d + j.1, by omega⟩ := by ext; simp; omega
  simp only [Fin.cons_succ, Fin.val_succ, hidx]

/-- Mean of `suffixReturn` under `suffixReturnPMF` equals `valueFuncAux`. -/
theorem pmfExpect_suffixReturn (M : EpisodicMDP S A H) (π : Policy S A H) :
    ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      pmfExpect (M.suffixReturnPMF π d hd s) (M.suffixReturn π d hd) =
        M.valueFuncAux π d hd s := by
  intro d
  induction d with
  | zero => intro _ s; simp [suffixReturnPMF, suffixReturn, valueFuncAux]
  | succ d ih =>
    intro hd s
    unfold suffixReturnPMF valueFuncAux
    rw [pmfExpect_bind]
    have hinner : ∀ sNext : S,
        pmfExpect ((M.suffixReturnPMF π d (by omega) sNext).map (Fin.cons s))
          (M.suffixReturn π (d + 1) hd) =
        M.reward ⟨H - (d + 1), by omega⟩ s (π ⟨H - (d + 1), by omega⟩ s) +
          M.valueFuncAux π d (by omega) sNext := by
      intro sNext
      rw [pmfExpect_map]
      simp_rw [M.suffixReturn_cons π d hd s]
      rw [pmfExpect_add, pmfExpect_const, ih (by omega) sNext]
    simp_rw [hinner]
    rw [pmfExpect_add, pmfExpect_const]

/-- Variance of `suffixReturn` under `suffixReturnPMF` equals `varValueFuncAux`. -/
theorem pmfVar_suffixReturn (M : EpisodicMDP S A H) (π : Policy S A H) :
    ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      pmfVar (M.suffixReturnPMF π d hd s) (M.suffixReturn π d hd) =
        M.varValueFuncAux π d hd s := by
  intro d
  induction d with
  | zero => intro _ s; simp [pmfVar, suffixReturnPMF, suffixReturn, varValueFuncAux]
  | succ d ih =>
    intro hd s
    let step : Fin H := ⟨H - (d + 1), by omega⟩
    rw [pmfVar, M.pmfExpect_suffixReturn π (d + 1) hd s]
    unfold suffixReturnPMF varValueFuncAux
    rw [pmfExpect_bind]
    have hval : M.valueFuncAux π (d + 1) hd s =
        M.reward step s (π step s) +
          pmfExpect (M.kernel step s (π step s)) (M.valueFuncAux π d (by omega)) := rfl
    have hinner : ∀ sNext : S,
        pmfExpect ((M.suffixReturnPMF π d (by omega) sNext).map (Fin.cons s))
          (fun τ ↦ (M.suffixReturn π (d + 1) hd τ - M.valueFuncAux π (d + 1) hd s) ^ 2) =
        (M.valueFuncAux π d (by omega) sNext -
            pmfExpect (M.kernel step s (π step s)) (M.valueFuncAux π d (by omega))) ^ 2 +
          M.varValueFuncAux π d (by omega) sNext := by
      intro sNext
      rw [pmfExpect_map]
      have hdecomp : ∀ (τ : Fin d → S),
          (M.suffixReturn π (d + 1) hd (Fin.cons s τ) - M.valueFuncAux π (d + 1) hd s) ^ 2 =
            (M.suffixReturn π d (by omega) τ - M.valueFuncAux π d (by omega) sNext) ^ 2 +
              2 * (M.valueFuncAux π d (by omega) sNext -
                pmfExpect (M.kernel step s (π step s)) (M.valueFuncAux π d (by omega))) *
                (M.suffixReturn π d (by omega) τ - M.valueFuncAux π d (by omega) sNext) +
              (M.valueFuncAux π d (by omega) sNext -
                pmfExpect (M.kernel step s (π step s)) (M.valueFuncAux π d (by omega))) ^ 2 := by
        intro τ
        rw [M.suffixReturn_cons π d hd s τ, hval]
        ring
      simp_rw [hdecomp]
      rw [pmfExpect_add, pmfExpect_add, pmfExpect_const_mul, pmfExpect_sub,
        M.pmfExpect_suffixReturn π d (by omega) sNext, pmfExpect_const, sub_self, mul_zero,
        add_zero, pmfExpect_const]
      have hvar_eq : pmfExpect (M.suffixReturnPMF π d (by omega) sNext)
          (fun τ ↦ (M.suffixReturn π d (by omega) τ - M.valueFuncAux π d (by omega) sNext) ^ 2) =
          M.varValueFuncAux π d (by omega) sNext := by
        have h := ih (by omega) sNext
        rw [pmfVar, M.pmfExpect_suffixReturn π d (by omega) sNext] at h
        exact h
      rw [hvar_eq]; ring
    simp_rw [hinner]
    rw [pmfExpect_add]
    have hvsucc : M.valueFunc π step.succ = M.valueFuncAux π d (by omega) := by
      ext x
      unfold valueFunc
      exact M.valueFuncAux_congr π _ _ (by simp [step]; omega) x
    rw [hvsucc]; rfl

/-- **Lemma E.3 (`lem:bellman_variance`, repaired RHS `σ Q`)**:
For any deterministic policy `π`, step `h : Fin H`, and `(s, a)`, the conditional return
variance from `(s, a)` equals `σ Q_h^π(s, a)`. -/
theorem bellman_variance_eq (M : EpisodicMDP S A H) (π : Policy S A H)
    (h : Fin H) (s : S) (a : A) :
    pmfExpect (M.kernel h s a) (fun sNext ↦
      pmfExpect (M.suffixReturnPMF π (H - (h.1 + 1)) (by omega) sNext) (fun τ ↦
        (M.reward h s a + M.suffixReturn π (H - (h.1 + 1)) (by omega) τ -
          M.qFunc π h s a) ^ 2)) =
      M.varQFunc π h s a := by
  let d := H - (h.1 + 1)
  have hd : d ≤ H := by omega
  have hvsucc : M.valueFunc π h.succ = M.valueFuncAux π d hd := rfl
  have hvvsucc : M.varValueFunc π h.succ = M.varValueFuncAux π d hd := rfl
  have hinner : ∀ sNext : S,
      pmfExpect (M.suffixReturnPMF π d hd sNext) (fun τ ↦
        (M.reward h s a + M.suffixReturn π d hd τ - M.qFunc π h s a) ^ 2) =
      (M.valueFunc π h.succ sNext - pmfExpect (M.kernel h s a) (M.valueFunc π h.succ)) ^ 2 +
        M.varValueFunc π h.succ sNext := by
    intro sNext
    have hdecomp : ∀ τ,
        (M.reward h s a + M.suffixReturn π d hd τ - M.qFunc π h s a) ^ 2 =
          (M.suffixReturn π d hd τ - M.valueFuncAux π d hd sNext) ^ 2 +
            2 * (M.valueFuncAux π d hd sNext -
              pmfExpect (M.kernel h s a) (M.valueFunc π h.succ)) *
              (M.suffixReturn π d hd τ - M.valueFuncAux π d hd sNext) +
            (M.valueFuncAux π d hd sNext -
              pmfExpect (M.kernel h s a) (M.valueFunc π h.succ)) ^ 2 := by
      intro τ; rw [qFunc_eq_bellman]; ring
    simp_rw [hdecomp]
    rw [pmfExpect_add, pmfExpect_add, pmfExpect_const_mul, pmfExpect_sub,
      M.pmfExpect_suffixReturn π d hd sNext, pmfExpect_const, sub_self, mul_zero,
      add_zero, pmfExpect_const]
    have hvar := M.pmfVar_suffixReturn π d hd sNext
    rw [pmfVar, M.pmfExpect_suffixReturn π d hd sNext] at hvar
    rw [hvar, hvsucc, hvvsucc]; ring
  change pmfExpect (M.kernel h s a) (fun sNext ↦
      pmfExpect (M.suffixReturnPMF π d hd sNext) (fun τ ↦
        (M.reward h s a + M.suffixReturn π d hd τ - M.qFunc π h s a) ^ 2)) = _
  simp_rw [hinner]
  rw [pmfExpect_add]; rfl

/-- **Lemma E.3 (`lem:bellman_variance`, second identity)**:
Total return variance starting at `s₀` equals `σ V_1^π(s₀)` and the occupancy-weighted sum of
one-step transition variances. -/
theorem bellman_variance_zero_eq (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    pmfVar (M.suffixReturnPMF π H le_rfl s₀) (M.suffixReturn π H le_rfl) =
      M.varValueFunc π 0 s₀ ∧
    M.varValueFunc π 0 s₀ =
      ∑ h : Fin H, ∑ s, ∑ a,
        M.occMeasure π s₀ h s a * pmfVar (M.kernel h s a) (M.valueFunc π h.succ) := by
  refine ⟨?_, M.varValueFunc_zero_eq_sum_occMeasure π s₀⟩
  simpa [varValueFunc] using M.pmfVar_suffixReturn π H le_rfl s₀

/-- Total return variance `σ V_1^π(s₀)` is bounded above by `H ^ 2`. -/
theorem varValueFunc_zero_le_sq (M : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    M.varValueFunc π 0 s₀ ≤ (H : ℝ) ^ 2 := by
  rw [← (M.bellman_variance_zero_eq π s₀).1]
  refine pmfVar_le_sq _ (Nat.cast_nonneg H) ?_ ?_
  · intro τ; exact Finset.sum_nonneg fun j _ ↦ M.reward_nonneg _ _ _
  · intro τ
    calc
      M.suffixReturn π H le_rfl τ ≤ ∑ _j : Fin H, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ M.reward_le_one _ _ _
      _ = (H : ℝ) := by simp

end EpisodicMDP

/-- **Formalization Note Counterexample (Lemma E.3 `eq:bellman_var`)**:
In the literal text of Eq. (`eq:bellman_var`), the right-hand side reads `Q_h^{i, π}(s, a)`
instead of `σ Q_h^{i, π}(s, a)`. For a deterministic 1-step MDP with constant reward `1`, the
conditional return variance is `0` while `Q_1^π(s, a) = 1`. -/
theorem bellman_variance_literal_counterexample :
    ∃ (M : EpisodicMDP Unit Unit 1) (π : Policy Unit Unit 1),
      M.varQFunc π 0 () () = 0 ∧ M.qFunc π 0 () () = 1 ∧
      M.varQFunc π 0 () () ≠ M.qFunc π 0 () () := by
  let M : EpisodicMDP Unit Unit 1 :=
    { kernel := fun _ _ _ ↦ PMF.pure ()
      reward := fun _ _ _ ↦ 1
      reward_nonneg := fun _ _ _ ↦ by norm_num
      reward_le_one := fun _ _ _ ↦ le_rfl }
  let π : Policy Unit Unit 1 := fun _ _ ↦ ()
  have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
  have hv : M.varQFunc π 0 () () = 0 := by
    rw [EpisodicMDP.varQFunc, hlast]
    have h1 : M.valueFunc π (Fin.last 1) = fun _ ↦ 0 := funext fun _ ↦ M.valueFunc_last π _
    have h2 : M.varValueFunc π (Fin.last 1) = fun _ ↦ 0 := funext fun _ ↦ M.varValueFunc_last π _
    rw [h1, h2]
    simp [pmfVar, M]
  have hq : M.qFunc π 0 () () = 1 := by
    rw [EpisodicMDP.qFunc, hlast]
    have h1 : M.valueFunc π (Fin.last 1) = fun _ ↦ 0 := funext fun _ ↦ M.valueFunc_last π _
    rw [h1]
    simp [M]
  exact ⟨M, π, hv, hq, by rw [hv, hq]; norm_num⟩

end Papers.arxiv_2410_22908
