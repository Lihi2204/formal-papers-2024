module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs
public import Papers.arxiv_2412_20365.StochTraj
public import Papers.arxiv_2412_20365.MartingaleMaximal

import Mathlib.Analysis.PSeries
import Papers.arxiv_2412_20365.Regularizers

/-!
# Bandit-Feedback Stochastic Discrete-Time FTXL Convergence

This module proves local high-probability superlinear convergence of discrete-time `(FTXL)` with
explicit-exploration importance-weighted bandit feedback (`thm:FTXL-bandit` in
`Body/Results.tex` and `Appendix/App-Discrete-Stoch.tex`) for Kyriakos Lotidis, Angeliki Giannou,
Panayotis Mertikopoulos, and Nicholas Bambos, *Accelerated regularized learning in finite
N-person games* (`arXiv:2412.20365v1`), under standard Lean axioms.

## Main results

- `Papers.«arxiv-2412.20365».thm_FTXL_bandit`: for any strict Nash equilibrium `aStar`,
  exploration schedule $\varepsilon_n = \varepsilon_0 / n^{\ell_\varepsilon}$ with
  $\varepsilon_0 \in (0, 1]$ and $\ell_\varepsilon \in (0, 1/2)$, and confidence level $\delta > 0$,
  there exist $\gamma_0 > 0$ and (for every $\gamma \in (0, \gamma_0)$) a neighborhood $U$ of the
  equilibrium such that any bandit-feedback `(FTXL)` trajectory initialized with
  $Q(y_0) \in U$ converges to equilibrium on a measurable event $E$ of probability at least
  $1 - \delta$, at the superlinear rate
  $\exp(C - c \gamma^2 T(T-1)/2 + \frac{5}{9} c \gamma^{9/5} T^{9/5})$ under the negentropy
  (logit) regularizer.
- `Papers.«arxiv-2412.20365».thm_FTXL_bandit_of_strict`: general strict-mixed-NE wrapper
  extracting the pure action profile via `IsStrictMixedNashEquilibrium.exists_pure`.
- `Papers.«arxiv-2412.20365».thm_FTXL_bandit_logit`: direct specialization to the logit
  regularizer `logitProfile`.
-/

namespace Papers.arxiv_2412_20365

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

public section

/-! ## Exploration Simplex and Telescoping Bias Bound -/

section BiasBound

private noncomputable def banditMixSimplex {B : Type*} [Fintype B] [Nonempty B]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : Convexity.StdSimplex ℝ B) :
    Convexity.StdSimplex ℝ B where
  weights := Finsupp.equivFunOnFinite.symm (banditMixWeight ε x)
  nonneg := fun α ↦ by
    simpa only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply] using
      (banditMixWeight_pos hε0 hε1 x α).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using sum_banditMixWeight ε x

private lemma weights_banditMixSimplex {B : Type*} [Fintype B] [Nonempty B]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : Convexity.StdSimplex ℝ B) (α : B) :
    (banditMixSimplex hε0 hε1 x).weights α = banditMixWeight ε x α := by
  simp [banditMixSimplex]

private lemma abs_mixedPayoff_le {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (σ : ∀ j, Convexity.StdSimplex ℝ (A j))
    {B : ℝ} (hB : ∀ a, |u i a| ≤ B) :
    |GameTheory.mixedPayoff u i σ| ≤ B := by
  classical
  rw [GameTheory.mixedPayoff_apply]
  have hprod_nn : ∀ a : ∀ j, A j, 0 ≤ ∏ j, (σ j).weights (a j) := fun a ↦
    Finset.prod_nonneg fun j _ ↦ (σ j).weights_nonneg (a j)
  have hprod_sum : ∑ a : ∀ j, A j, ∏ j, (σ j).weights (a j) = 1 := by
    rw [← Fintype.prod_sum fun j α ↦ (σ j).weights α]
    simp [Convexity.StdSimplex.total_of_fintype]
  calc |∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * u i a|
      ≤ ∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * |u i a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg (hprod_nn a)])
    _ ≤ (∑ a : ∀ j, A j, ∏ j, (σ j).weights (a j)) * B := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hB a) (hprod_nn a)
    _ = B := by rw [hprod_sum, one_mul]

private lemma abs_mixedPayoff_update_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i j : ι)
    (ρ : ∀ k, Convexity.StdSimplex ℝ (A k)) (σj τj : Convexity.StdSimplex ℝ (A j))
    {B : ℝ} (hB : ∀ a, |u i a| ≤ B) :
    |GameTheory.mixedPayoff u i (Function.update ρ j σj) -
        GameTheory.mixedPayoff u i (Function.update ρ j τj)| ≤
      B * ∑ β : A j, |σj.weights β - τj.weights β| := by
  rw [GameTheory.mixedPayoff_update_any_eq_sum u i j ρ σj,
    GameTheory.mixedPayoff_update_any_eq_sum u i j ρ τj, ← Finset.sum_sub_distrib]
  calc |∑ β : A j, (σj.weights β * GameTheory.mixedPayoff u i (Function.update ρ j (.single β)) -
          τj.weights β * GameTheory.mixedPayoff u i (Function.update ρ j (.single β)))|
      ≤ ∑ β : A j, |σj.weights β - τj.weights β| *
          |GameTheory.mixedPayoff u i (Function.update ρ j (.single β))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun β _ ↦ by
          rw [← sub_mul, abs_mul])
    _ ≤ B * ∑ β : A j, |σj.weights β - τj.weights β| := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun β _ ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_mixedPayoff_le u i _ hB) (abs_nonneg _)

private lemma abs_mixedPayoff_sub_le_telescoping {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (σ τ : ∀ j, Convexity.StdSimplex ℝ (A j))
    {B : ℝ} (hB : ∀ a, |u i a| ≤ B) (s : Finset ι) :
    |GameTheory.mixedPayoff u i (fun j ↦ if j ∈ s then σ j else τ j) -
        GameTheory.mixedPayoff u i τ| ≤
      B * ∑ j ∈ s, ∑ β : A j, |(σ j).weights β - (τ j).weights β| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    let ρ : ∀ j, Convexity.StdSimplex ℝ (A j) := fun j ↦ if j ∈ s then σ j else τ j
    have h1 : (fun j ↦ if j ∈ insert k s then σ j else τ j) = Function.update ρ k (σ k) :=
      funext fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [ρ, hjk]
    have h2 : ρ = Function.update ρ k (τ k) := funext fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [ρ, hk]
      · simp [ρ, hjk]
    have hstep : |GameTheory.mixedPayoff u i (Function.update ρ k (σ k)) -
        GameTheory.mixedPayoff u i ρ| ≤
        B * ∑ β : A k, |(σ k).weights β - (τ k).weights β| := by
      conv_lhs => rw [h2]
      rw [Function.update_idem]
      exact abs_mixedPayoff_update_sub_le u i k ρ (σ k) (τ k) hB
    rw [h1, Finset.sum_insert hk, mul_add]
    exact (abs_sub_le _ (GameTheory.mixedPayoff u i ρ) _).trans (add_le_add hstep ih)

private lemma sum_abs_banditMixWeight_sub_le {B : Type*} [Fintype B] [Nonempty B]
    {ε : ℝ} (hε0 : 0 ≤ ε) (x : Convexity.StdSimplex ℝ B) :
    ∑ β : B, |banditMixWeight ε x β - x.weights β| ≤ 2 * ε := by
  have hcard : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ β : B, |banditMixWeight ε x β - x.weights β|
      = ε * ∑ β : B, |1 / (Fintype.card B : ℝ) - x.weights β| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [banditMixWeight_apply, show (1 - ε) * x.weights β + ε / (Fintype.card B : ℝ) -
          x.weights β = ε * (1 / (Fintype.card B : ℝ) - x.weights β) by ring,
          abs_mul, abs_of_nonneg hε0]
    _ ≤ ε * ∑ β : B, (1 / (Fintype.card B : ℝ) + x.weights β) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) hε0
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (x.weights_nonneg β)])
    _ = 2 * ε := by
        rw [Finset.sum_add_distrib, x.total_of_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one_div, div_self hcard]
        ring

private lemma abs_payoffVector_banditMix_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (α : A i)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a, |u i a| ≤ B) :
    |payoffVector u i (fun j ↦ banditMixSimplex hε0 hε1 (x j)) α - payoffVector u i x α| ≤
      2 * B * (Fintype.card ι : ℝ) * ε := by
  let σ := Function.update (fun j ↦ banditMixSimplex hε0 hε1 (x j)) i (.single α)
  let τ := Function.update x i (.single α)
  have htele := abs_mixedPayoff_sub_le_telescoping u i σ τ hB Finset.univ
  have hfun : (fun j ↦ if j ∈ (Finset.univ : Finset ι) then σ j else τ j) = σ := by
    ext j β; simp
  rw [payoffVector_apply, payoffVector_apply]
  refine (htele.trans_eq' (by rw [hfun])).trans ?_
  have hcoord : ∀ j : ι, ∑ β : A j, |(σ j).weights β - (τ j).weights β| ≤ 2 * ε := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp only [σ, τ, Function.update_self, sub_self, abs_zero, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num) hε0.le
    · simp only [σ, τ, Function.update_of_ne hji, weights_banditMixSimplex]
      exact sum_abs_banditMixWeight_sub_le hε0.le (x j)
  calc B * ∑ j ∈ (Finset.univ : Finset ι), ∑ β : A j, |(σ j).weights β - (τ j).weights β|
      ≤ B * ∑ _j ∈ (Finset.univ : Finset ι), (2 * ε) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord j) hB0
    _ = 2 * B * (Fintype.card ι : ℝ) * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end BiasBound

/-! ## Conditional Expectation of the Importance-Weighted Estimator -/

section BanditMartingale

private lemma sum_banditIweSignal_mul_prod_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (α : A i) :
    ∑ b : ∀ j, A j, banditIweSignal u ε x b i α *
        (∏ j, banditMixWeight ε (x j) (b j)) =
      payoffVector u i (fun j ↦ banditMixSimplex hε0 hε1 (x j)) α := by
  rw [payoffVector_apply, GameTheory.mixedPayoff_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [banditIweSignal_apply]
  by_cases hbi : b i = α
  · simp only [hbi, ↓reduceIte]
    have hsplit1 : ∏ j, banditMixWeight ε (x j) (b j) =
        banditMixWeight ε (x i) α *
          ∏ j ∈ Finset.univ.erase i, banditMixWeight ε (x j) (b j) := by
      rw [← hbi, Finset.mul_prod_erase Finset.univ (fun j ↦ banditMixWeight ε (x j) (b j))
        (Finset.mem_univ i)]
    have hsplit2 :
        ∏ j, (Function.update (fun k ↦ banditMixSimplex hε0 hε1 (x k)) i (.single α) j).weights
            (b j) =
          ∏ j ∈ Finset.univ.erase i, banditMixWeight ε (x j) (b j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, Convexity.StdSimplex.weights_single, hbi,
        Finsupp.single_eq_same, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hji, weights_banditMixSimplex]
    have hpos : banditMixWeight ε (x i) α ≠ 0 := (banditMixWeight_pos hε0 hε1 (x i) α).ne'
    rw [hsplit1, hsplit2]
    field_simp [hpos]
  · simp only [hbi, ↓reduceIte, zero_mul]
    symm
    refine mul_eq_zero_of_left ?_ _
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [Function.update_self, Convexity.StdSimplex.weights_single, Ne.symm hbi]

private lemma stronglyMeasurable_weights_mirrorProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω} (K : ι → DecomposableKernel)
    {y : Ω → ∀ i, A i → ℝ} (hy : StronglyMeasurable[m] y) (j : ι) (β : A j) :
    StronglyMeasurable[m] (fun ω ↦ (mirrorProfile K (y ω) j).weights β) :=
  ((Convexity.StdSimplex.continuous_weights_apply ℝ β).comp
    ((continuous_apply j).comp (continuous_mirrorProfile K))).comp_stronglyMeasurable hy

private lemma stronglyMeasurable_banditMixWeight_x {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω}
    (K : ι → DecomposableKernel) (ε : ℝ) {y : Ω → ∀ i, A i → ℝ}
    {x : Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hy : StronglyMeasurable[m] y) (hx : ∀ ω, x ω = mirrorProfile K (y ω))
    (j : ι) (β : A j) :
    StronglyMeasurable[m] (fun ω ↦ banditMixWeight ε (x ω j) β) := by
  rw [show (fun ω ↦ banditMixWeight ε (x ω j) β) =
    fun ω ↦ (1 - ε) * (mirrorProfile K (y ω) j).weights β + ε / (Fintype.card (A j) : ℝ) from
      funext fun ω ↦ by rw [hx ω, banditMixWeight_apply]]
  exact ((stronglyMeasurable_weights_mirrorProfile K hy j β).const_mul _).add
    stronglyMeasurable_const

private lemma stronglyMeasurable_banditIweSignal_fixed {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω}
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (ε : ℝ)
    {y : Ω → ∀ i, A i → ℝ} {x : Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hy : StronglyMeasurable[m] y) (hx : ∀ ω, x ω = mirrorProfile K (y ω))
    (b : ∀ j, A j) (i : ι) (α : A i) :
    StronglyMeasurable[m] (fun ω ↦ banditIweSignal u ε (x ω) b i α) := by
  by_cases hbi : b i = α
  · rw [show (fun ω ↦ banditIweSignal u ε (x ω) b i α) =
      fun ω ↦ u i b / banditMixWeight ε (x ω i) α from
        funext fun ω ↦ by simp [banditIweSignal_apply, hbi]]
    exact stronglyMeasurable_const.div (stronglyMeasurable_banditMixWeight_x K ε hy hx i α)
  · rw [show (fun ω ↦ banditIweSignal u ε (x ω) b i α) = fun _ ↦ 0 from
      funext fun ω ↦ by simp [banditIweSignal_apply, hbi]]
    exact stronglyMeasurable_const

private lemma stronglyMeasurable_payoffVector_banditMix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω}
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {y : Ω → ∀ i, A i → ℝ} {x : Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hy : StronglyMeasurable[m] y) (hx : ∀ ω, x ω = mirrorProfile K (y ω))
    (i : ι) (α : A i) :
    StronglyMeasurable[m]
      (fun ω ↦ payoffVector u i (fun j ↦ banditMixSimplex hε0 hε1 (x ω j)) α) := by
  have hfun : (fun ω ↦ payoffVector u i (fun j ↦ banditMixSimplex hε0 hε1 (x ω j)) α) =
      fun ω ↦ ∑ b : ∀ j, A j,
        (∏ j, (Function.update (fun k ↦ banditMixSimplex hε0 hε1 (x ω k)) i (.single α) j).weights
          (b j)) * u i b := by
    ext ω; rw [payoffVector_apply, GameTheory.mixedPayoff_apply]
  rw [hfun]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  refine (Finset.stronglyMeasurable_fun_prod Finset.univ fun j _ ↦ ?_).mul_const (u i b)
  by_cases hji : j = i
  · subst hji
    have hc : (fun ω ↦ (Function.update (fun k ↦ banditMixSimplex hε0 hε1 (x ω k))
        j (.single α) j).weights (b j)) = fun _ ↦ (Convexity.StdSimplex.single (R := ℝ) α).weights
        (b j) := by ext ω; simp
    rw [hc]
    exact stronglyMeasurable_const
  · have hm : (fun ω ↦ (Function.update (fun k ↦ banditMixSimplex hε0 hε1 (x ω k))
        i (.single α) j).weights (b j)) = fun ω ↦ banditMixWeight ε (x ω j) (b j) := by
      ext ω; rw [Function.update_of_ne hji, weights_banditMixSimplex]
    rw [hm]
    exact stronglyMeasurable_banditMixWeight_x K ε hy hx j (b j)

private lemma abs_banditIweSignal_le {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (b : ∀ j, A j) (i : ι) (α : A i)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : |u i b| ≤ B) :
    |banditIweSignal u ε x b i α| ≤ B * (Fintype.card (A i) : ℝ) / ε := by
  rw [banditIweSignal_apply]
  split_ifs with hbi
  · have hw_lo : ε / (Fintype.card (A i) : ℝ) ≤ banditMixWeight ε (x i) α := by
      rw [banditMixWeight_apply]
      have h1 : 0 ≤ (1 - ε) * (x i).weights α :=
        mul_nonneg (sub_nonneg.mpr hε1) ((x i).weights_nonneg α)
      linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card (A i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : 0 < ε / (Fintype.card (A i) : ℝ) := div_pos hε0 hcard_pos
    rw [abs_div, abs_of_pos (banditMixWeight_pos hε0 hε1 (x i) α)]
    calc |u i b| / banditMixWeight ε (x i) α
        ≤ B / banditMixWeight ε (x i) α :=
          div_le_div_of_nonneg_right hB (banditMixWeight_pos hε0 hε1 (x i) α).le
      _ ≤ B / (ε / (Fintype.card (A i) : ℝ)) :=
          div_le_div_of_nonneg_left hB0 hden_pos hw_lo
      _ = B * (Fintype.card (A i) : ℝ) / ε := by
          rw [div_div_eq_mul_div]
  · rw [abs_zero]
    exact div_nonneg (mul_nonneg hB0 (Nat.cast_nonneg _)) hε0.le

private lemma integrable_finset_sum_fun {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma condExp_finset_sum_fun {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.of_eq (condExp_zero (m := m) (μ := μ))
  | cons a s ha ih =>
    have hrest : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        (fun ω ↦ f a ω) + (fun ω ↦ ∑ i ∈ s, f i ω) :=
      funext fun ω ↦ Finset.sum_cons _
    rw [hfun]
    have hadd := condExp_add (hf a (Finset.mem_cons_self a s)) hrest m
    filter_upwards [hadd, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)] with ω hω1 hω2
    simp only [Pi.add_apply] at hω1
    rw [hω1, hω2, Finset.sum_cons]

private lemma condExp_banditIweSignal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {γ : ℝ} {ε : ℕ → ℝ}
    {y₀ : ∀ i, A i → ℝ} {y p : ℕ → Ω → ∀ i, A i → ℝ}
    {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)} {a : ℕ → Ω → ∀ i, A i}
    (hB : IsBanditFtxl u K γ ε y₀ μ ℱ y p x a)
    {n : ℕ} (hn : 1 ≤ n) (hε0 : 0 < ε n) (hε1 : ε n ≤ 1) (i : ι) (α : A i) :
    μ[fun ω ↦ banditIweSignal u (ε n) (x n ω) (a n ω) i α | ℱ n] =ᵐ[μ]
      fun ω ↦ payoffVector u i (fun j ↦ banditMixSimplex hε0 hε1 (x n ω j)) α := by
  obtain ⟨-, hy_meas, ha_meas, ha_ce, hrec⟩ := (isBanditFtxl_iff _ _ _ _ _ _ _ _ _ _ _).mp hB
  have hx_eq : ∀ ω, x n ω = mirrorProfile K (y n ω) := fun ω ↦
    ((isDiscreteFtxlRec_iff _ _ _ _ _ _).mp (hrec ω)).2.2.2 n hn
  let B_u : ℝ := 1 + ∑ b : ∀ j, A j, |u i b|
  have hB0 : 0 ≤ B_u := by
    have : 0 ≤ ∑ b : ∀ j, A j, |u i b| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hB_le : ∀ b : ∀ j, A j, |u i b| ≤ B_u := fun b ↦ by
    have h1 := Finset.single_le_sum (f := fun c : ∀ j, A j ↦ |u i c|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    linarith
  let f : (∀ j, A j) → Ω → ℝ := fun b ω ↦ banditIweSignal u (ε n) (x n ω) b i α
  let ind : (∀ j, A j) → Ω → ℝ := fun b ↦ {ω | a n ω = b}.indicator (fun _ ↦ (1 : ℝ))
  have hdecomp : (fun ω ↦ banditIweSignal u (ε n) (x n ω) (a n ω) i α) =
      fun ω ↦ ∑ b : ∀ j, A j, f b ω * ind b ω := by
    ext ω
    have hsingle : ∀ b : ∀ j, A j,
        f b ω * ind b ω =
          if b = a n ω then banditIweSignal u (ε n) (x n ω) (a n ω) i α else 0 := fun b ↦ by
      by_cases hb : b = a n ω
      · subst hb
        have hmem : ω ∈ {ω' | a n ω' = a n ω} := rfl
        simp [f, ind, hmem]
      · have hnot : ω ∉ {ω' | a n ω' = b} := fun h ↦ hb h.symm
        simp [ind, hnot, hb]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hf_meas : ∀ b : ∀ j, A j, StronglyMeasurable[ℱ n] (f b) := fun b ↦
    stronglyMeasurable_banditIweSignal_fixed u K (ε n) (hy_meas n hn) hx_eq b i α
  have hind_int : ∀ b : ∀ j, A j, Integrable (ind b) μ := fun b ↦
    (integrable_const (1 : ℝ)).indicator (ℱ.le (n + 1) _ (ha_meas n hn b))
  have hprod_int : ∀ b : ∀ j, A j, Integrable (fun ω ↦ f b ω * ind b ω) μ := fun b ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ f b ω * ind b ω) :=
      ((hf_meas b).mono (ℱ.le n)).mul
        (stronglyMeasurable_const.indicator (ℱ.le (n + 1) _ (ha_meas n hn b)))
    refine (integrable_const (B_u * (Fintype.card (A i) : ℝ) / ε n)).mono'
      hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hind_le : |ind b ω| ≤ 1 := by
      by_cases hω : a n ω = b <;> simp [ind, hω]
    have hf_le : |f b ω| ≤ B_u * (Fintype.card (A i) : ℝ) / ε n :=
      abs_banditIweSignal_le u hε0 hε1 (x n ω) b i α hB0 (hB_le b)
    calc |f b ω| * |ind b ω| ≤ (B_u * (Fintype.card (A i) : ℝ) / ε n) * 1 :=
          mul_le_mul hf_le hind_le (abs_nonneg _)
            (div_nonneg (mul_nonneg hB0 (Nat.cast_nonneg _)) hε0.le)
      _ = B_u * (Fintype.card (A i) : ℝ) / ε n := mul_one _
  have hsum_ce : μ[fun ω ↦ ∑ b : ∀ j, A j, f b ω * ind b ω | ℱ n] =ᵐ[μ]
      fun ω ↦ ∑ b : ∀ j, A j, μ[fun ω' ↦ f b ω' * ind b ω' | ℱ n] ω :=
    condExp_finset_sum_fun Finset.univ fun b _ ↦ hprod_int b
  have hterm_ce : ∀ b : ∀ j, A j, μ[fun ω ↦ f b ω * ind b ω | ℱ n] =ᵐ[μ]
      fun ω ↦ f b ω * ∏ j, banditMixWeight (ε n) (x n ω j) (b j) := fun b ↦ by
    have hmul := condExp_mul_of_stronglyMeasurable_left (hf_meas b) (hprod_int b) (hind_int b)
    refine hmul.trans ?_
    filter_upwards [ha_ce n hn b] with ω hω
    simp only [Pi.mul_apply, ind, hω]
  have hall_ce : ∀ᵐ ω ∂μ, ∀ b : ∀ j, A j,
      μ[fun ω' ↦ f b ω' * ind b ω' | ℱ n] ω =
        f b ω * ∏ j, banditMixWeight (ε n) (x n ω j) (b j) :=
    ae_all_iff.mpr hterm_ce
  rw [hdecomp]
  filter_upwards [hsum_ce, hall_ce] with ω hω1 hω2
  rw [hω1]
  have heq : ∑ b : ∀ j, A j, μ[fun ω' ↦ f b ω' * ind b ω' | ℱ n] ω =
      ∑ b : ∀ j, A j, f b ω * ∏ j, banditMixWeight (ε n) (x n ω j) (b j) :=
    Finset.sum_congr rfl fun b _ ↦ hω2 b
  rw [heq]
  exact sum_banditIweSignal_mul_prod_eq u hε0 hε1 (x n ω) i α

private lemma stronglyMeasurable_banditIweSignal_step {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (ε : ℝ)
    {y : Ω → ∀ i, A i → ℝ} {x : Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    {a : Ω → ∀ i, A i} {n : ℕ}
    (hy : StronglyMeasurable[ℱ n] y) (hx : ∀ ω, x ω = mirrorProfile K (y ω))
    (ha : ∀ b : ∀ j, A j, MeasurableSet[ℱ (n + 1)] {ω | a ω = b})
    (i : ι) (α : A i) :
    StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ banditIweSignal u ε (x ω) (a ω) i α) := by
  have := Fintype.ofFinite ι
  classical
  have hdecomp : (fun ω ↦ banditIweSignal u ε (x ω) (a ω) i α) =
      fun ω ↦ ∑ b : ∀ j, A j,
        banditIweSignal u ε (x ω) b i α * {ω' | a ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hsingle : ∀ b : ∀ j, A j,
        banditIweSignal u ε (x ω) b i α * {ω' | a ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω =
          if b = a ω then banditIweSignal u ε (x ω) (a ω) i α else 0 := fun b ↦ by
      by_cases hb : b = a ω
      · subst hb
        rw [Set.indicator_of_mem (rfl : a ω = a ω)]
        simp
      · have hnot : ω ∉ {ω' | a ω' = b} := fun h ↦ hb h.symm
        simp [hb, Set.indicator_of_notMem hnot]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdecomp]
  let : MeasurableSpace Ω := ℱ (n + 1)
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  have hf : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ banditIweSignal u ε (x ω) b i α) :=
    (stronglyMeasurable_banditIweSignal_fixed u K ε hy hx b i α).mono (ℱ.mono (Nat.le_succ n))
  have hind : StronglyMeasurable[ℱ (n + 1)] ({ω' | a ω' = b}.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (ha b)
  exact hf.mul hind

end BanditMartingale

/-! ## Local High-Probability Convergence for Bandit-Feedback FTXL -/

section BanditConvergence

private lemma continuous_profileDist_right {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    Continuous (fun x : ∀ i, Convexity.StdSimplex ℝ (A i) ↦ profileDist x x₀) := by
  have hweights : Continuous
      (profileWeights : (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun α ↦ by
      rw [show (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦ profileWeights x i α) =
        fun x ↦ (x i).weights α from funext fun x ↦ profileWeights_apply x i α]
      exact (Convexity.StdSimplex.continuous_weights_apply ℝ α).comp (continuous_apply i)
  rw [show (fun x : ∀ i, Convexity.StdSimplex ℝ (A i) ↦ profileDist x x₀) =
    fun x ↦ ‖profileWeights x - profileWeights x₀‖ from funext fun x ↦ profileDist_def x x₀]
  exact (hweights.sub continuous_const).norm

private lemma profileDist_lt_mem_nhds {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)) {δ : ℝ} (hδ : 0 < δ) :
    {x : ∀ i, Convexity.StdSimplex ℝ (A i) | profileDist x x₀ < δ} ∈ 𝓝 x₀ := by
  refine (isOpen_lt (continuous_profileDist_right x₀) continuous_const).mem_nhds ?_
  change profileDist x₀ x₀ < δ; rw [profileDist_def, sub_self, norm_zero]; exact hδ

private lemma momentum_diff_eq_sum_signal {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {K : ι → DecomposableKernel} {γ : ℝ} {signal : ℕ → ∀ i, A i → ℝ}
    {y p : ℕ → ∀ i, A i → ℝ} {x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hRec : IsDiscreteFtxlRec K γ signal y p x) (i : ι) (α β : A i) (n : ℕ) :
    p (n + 1) i β - p (n + 1) i α =
      γ * ∑ k ∈ Finset.Icc 1 n, (signal k i β - signal k i α) := by
  obtain ⟨hp1, hp_rec, -, -⟩ := (isDiscreteFtxlRec_iff _ _ _ _ _ _).mp hRec
  induction n with
  | zero => simp [hp1]
  | succ n ih =>
    have hstep := hp_rec (n + 1) (by omega)
    have hβ := congrArg (fun f ↦ f i β) hstep
    have hα := congrArg (fun f ↦ f i α) hstep
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hβ hα
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]; linarith

private lemma eps_sched_bounds {ε₀ ℓ_ε : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hℓ0 : 0 < ℓ_ε) {n : ℕ} (hn : 1 ≤ n) :
    0 < ε₀ / (n : ℝ) ^ ℓ_ε ∧ ε₀ / (n : ℝ) ^ ℓ_ε ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ℓ_ε := Real.one_le_rpow hn1 hℓ0.le
  have hpow_pos : 0 < (n : ℝ) ^ ℓ_ε := lt_of_lt_of_le zero_lt_one hpow_ge
  refine ⟨div_pos hε₀0 hpow_pos, ?_⟩
  exact (div_le_one hpow_pos).mpr (hε₀1.trans hpow_ge)

private lemma rpow_bdg_ratio_bound {γ σ₀ ℓ_ε μ_exp q : ℝ}
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hℓ0 : 0 < ℓ_ε) (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, γ ^ (q / 2 + 1) * (σ₀ * (k : ℝ) ^ ℓ_ε) ^ q) /
        (∑ _k ∈ Finset.Icc 1 n, γ) ^ (1 + q * (μ_exp - 1 / 2)) ≤
      σ₀ ^ q * γ ^ (q * (1 - μ_exp)) * ((n : ℝ) ^ (q * (μ_exp - ℓ_ε - 1 / 2)))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0 : 0 < q := by linarith
  have hS : ∑ _k ∈ Finset.Icc 1 n, γ = γ * (n : ℝ) := by
    simp [Nat.card_Icc, mul_comm]
  have hnum : ∑ k ∈ Finset.Icc 1 n, γ ^ (q / 2 + 1) * (σ₀ * (k : ℝ) ^ ℓ_ε) ^ q ≤
      γ ^ (q / 2 + 1) * σ₀ ^ q * (n : ℝ) ^ (ℓ_ε * q + 1) := by
    calc ∑ k ∈ Finset.Icc 1 n, γ ^ (q / 2 + 1) * (σ₀ * (k : ℝ) ^ ℓ_ε) ^ q
        ≤ ∑ _k ∈ Finset.Icc 1 n, γ ^ (q / 2 + 1) * (σ₀ ^ q * (n : ℝ) ^ (ℓ_ε * q)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
          rw [Real.mul_rpow hσ₀.le (Real.rpow_nonneg hk1 ℓ_ε), ← Real.rpow_mul hk1]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk1 hkn (mul_nonneg hℓ0.le hq0.le))
              (Real.rpow_nonneg hσ₀.le q)) (Real.rpow_nonneg hγ.le _)
      _ = (n : ℝ) * (γ ^ (q / 2 + 1) * (σ₀ ^ q * (n : ℝ) ^ (ℓ_ε * q))) := by
          simp [Nat.card_Icc]
      _ = γ ^ (q / 2 + 1) * σ₀ ^ q * ((n : ℝ) ^ (ℓ_ε * q) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = γ ^ (q / 2 + 1) * σ₀ ^ q * (n : ℝ) ^ (ℓ_ε * q + 1) := by
          rw [← Real.rpow_add hn_pos]
  rw [hS]
  have hden_pos : 0 < (γ * (n : ℝ)) ^ (1 + q * (μ_exp - 1 / 2)) :=
    Real.rpow_pos_of_pos (mul_pos hγ hn_pos) _
  refine (div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq ?_
  rw [Real.mul_rpow hγ.le hn_pos.le]
  have hγ_pow : γ ^ (q / 2 + 1) / γ ^ (1 + q * (μ_exp - 1 / 2)) = γ ^ (q * (1 - μ_exp)) := by
    rw [← Real.rpow_sub hγ]
    congr 1
    ring
  have hn_pow : (n : ℝ) ^ (ℓ_ε * q + 1) / (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2)) =
      ((n : ℝ) ^ (q * (μ_exp - ℓ_ε - 1 / 2)))⁻¹ := by
    rw [← Real.rpow_sub hn_pos,
      show (ℓ_ε * q + 1) - (1 + q * (μ_exp - 1 / 2)) = -(q * (μ_exp - ℓ_ε - 1 / 2)) by ring,
      Real.rpow_neg hn_pos.le]
  calc γ ^ (q / 2 + 1) * σ₀ ^ q * (n : ℝ) ^ (ℓ_ε * q + 1) /
        (γ ^ (1 + q * (μ_exp - 1 / 2)) * (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2)))
      = σ₀ ^ q * (γ ^ (q / 2 + 1) / γ ^ (1 + q * (μ_exp - 1 / 2))) *
          ((n : ℝ) ^ (ℓ_ε * q + 1) / (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2))) := by ring
    _ = σ₀ ^ q * γ ^ (q * (1 - μ_exp)) * ((n : ℝ) ^ (q * (μ_exp - ℓ_ε - 1 / 2)))⁻¹ := by
        rw [hγ_pow, hn_pow]

private noncomputable def banditMixProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {ε₀ ℓ_ε : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    (k : ℕ) (x : ∀ i, Convexity.StdSimplex ℝ (A i)) (j : ι) :
    Convexity.StdSimplex ℝ (A j) :=
  let hεk := eps_sched_bounds hε₀0 hε₀1 hℓ0 (Nat.le_max_left 1 k)
  banditMixSimplex hεk.1 hεk.2 (x j)

private lemma banditMixProfile_eq {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {ε₀ ℓ_ε : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    {k : ℕ} (hk : 1 ≤ k) (x : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    banditMixProfile hε₀0 hε₀1 hℓ0 k x =
      fun j ↦
        banditMixSimplex (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1
          (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2 (x j) := by
  ext j α
  simp [banditMixProfile, weights_banditMixSimplex, max_eq_right hk]

private noncomputable def banditNoiseInc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε₀ ℓ_ε : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    {Ω : Type*} (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
    (aStar : ∀ i, A i) (q : Σ i, A i) (k : ℕ) (ω : Ω) : ℝ :=
  if 1 ≤ k then
    let xHat := banditMixProfile hε₀0 hε₀1 hℓ0 k (x k ω)
    (banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 q.2 -
      banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 (aStar q.1)) -
    (payoffVector u q.1 xHat q.2 - payoffVector u q.1 xHat (aStar q.1))
  else 0

private lemma banditNoiseInc_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε₀ ℓ_ε : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    {Ω : Type*} (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
    (aStar : ∀ i, A i) (q : Σ i, A i) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q k ω =
      (banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 q.2 -
        banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 (aStar q.1)) -
      (payoffVector u q.1
          (fun j ↦ banditMixSimplex (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1
            (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2 (x k ω j)) q.2 -
        payoffVector u q.1
          (fun j ↦ banditMixSimplex (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1
            (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2 (x k ω j)) (aStar q.1)) := by
  simp only [banditNoiseInc, hk, ↓reduceIte, banditMixProfile_eq hε₀0 hε₀1 hℓ0 hk]

private lemma banditNoiseInc_stronglyMeasurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {ε₀ ℓ_ε γ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    {y₀ : ∀ i, A i → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ}
    {y p : ℕ → Ω → ∀ i, A i → ℝ} {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    {a : ℕ → Ω → ∀ i, A i}
    (hBandit : IsBanditFtxl u K γ (fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε) y₀ μ ℱ y p x a)
    (aStar : ∀ i, A i) (q : Σ i, A i) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k + 1)] (banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q k) := by
  obtain ⟨-, hy_meas, ha_meas, -, hrec⟩ := (isBanditFtxl_iff _ _ _ _ _ _ _ _ _ _ _).mp hBandit
  have hx_eq : ∀ ω, x k ω = mirrorProfile K (y k ω) := fun ω ↦
    ((isDiscreteFtxlRec_iff _ _ _ _ _ _).mp (hrec ω)).2.2.2 k hk
  have hfun : banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q k = fun ω ↦
      (banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 q.2 -
        banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 (aStar q.1)) -
      (payoffVector u q.1
          (fun j ↦ banditMixSimplex (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1
            (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2 (x k ω j)) q.2 -
        payoffVector u q.1
          (fun j ↦ banditMixSimplex (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1
            (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2 (x k ω j)) (aStar q.1)) :=
    funext fun ω ↦ banditNoiseInc_eq u hε₀0 hε₀1 hℓ0 x a aStar q hk ω
  rw [hfun]
  have h1 := stronglyMeasurable_banditIweSignal_step u K (ε₀ / (k : ℝ) ^ ℓ_ε) (hy_meas k hk)
    hx_eq (ha_meas k hk) q.1 q.2
  have h2 := stronglyMeasurable_banditIweSignal_step u K (ε₀ / (k : ℝ) ^ ℓ_ε) (hy_meas k hk)
    hx_eq (ha_meas k hk) q.1 (aStar q.1)
  have h3 := (stronglyMeasurable_payoffVector_banditMix u K
    (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1 (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2
    (hy_meas k hk) hx_eq q.1 q.2).mono (ℱ.mono (Nat.le_succ k))
  have h4 := (stronglyMeasurable_payoffVector_banditMix u K
    (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).1 (eps_sched_bounds hε₀0 hε₀1 hℓ0 hk).2
    (hy_meas k hk) hx_eq q.1 (aStar q.1)).mono (ℱ.mono (Nat.le_succ k))
  exact (h1.sub h2).sub (h3.sub h4)

private lemma abs_banditNoiseInc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε₀ ℓ_ε B_u A_max : ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    (hB_pos : 0 < B_u) (hB_le : ∀ i b, |u i b| ≤ B_u)
    (hA_ge1 : 1 ≤ A_max) (hA_le : ∀ i, (Fintype.card (A i) : ℝ) ≤ A_max)
    {Ω : Type*} (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
    (aStar : ∀ i, A i) (q : Σ i, A i) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    |banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q k ω| ≤
      (4 * B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε := by
  rw [banditNoiseInc_eq u hε₀0 hε₀1 hℓ0 x a aStar q hk ω]
  have hεk := eps_sched_bounds hε₀0 hε₀1 hℓ0 hk
  have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ℓ_ε := Real.one_le_rpow (by exact_mod_cast hk) hℓ0.le
  let xHat := fun j ↦ banditMixSimplex hεk.1 hεk.2 (x k ω j)
  have hiwe : ∀ α : A q.1,
      |banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 α| ≤
        (B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε := fun α ↦ by
    have h1 := abs_banditIweSignal_le u hεk.1 hεk.2 (x k ω) (a k ω) q.1 α hB_pos.le
      (hB_le q.1 (a k ω))
    have h2 : B_u * (Fintype.card (A q.1) : ℝ) / (ε₀ / (k : ℝ) ^ ℓ_ε) ≤
        B_u * A_max / (ε₀ / (k : ℝ) ^ ℓ_ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hA_le q.1) hB_pos.le) hεk.1.le
    exact (h1.trans h2).trans_eq (by rw [div_div_eq_mul_div, mul_div_right_comm])
  have hpay : ∀ α : A q.1,
      |payoffVector u q.1 xHat α| ≤ (B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε := fun α ↦ by
    rw [payoffVector_apply]
    have h1 := abs_mixedPayoff_le u q.1 (Function.update xHat q.1 (.single α)) (hB_le q.1)
    have h2 : B_u ≤ B_u * A_max := le_mul_of_one_le_right hB_pos.le hA_ge1
    have h3 : B_u * A_max ≤ B_u * A_max / ε₀ :=
      (le_div_iff₀ hε₀0).mpr (mul_le_of_le_one_right (by positivity) hε₀1)
    have h4 := le_mul_of_one_le_right (by positivity : 0 ≤ B_u * A_max / ε₀) hpow_ge1
    linarith
  calc |banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 q.2 -
        banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 (aStar q.1) -
        (payoffVector u q.1 xHat q.2 - payoffVector u q.1 xHat (aStar q.1))|
      ≤ |banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 q.2 -
          banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 (aStar q.1)| +
        |payoffVector u q.1 xHat q.2 - payoffVector u q.1 xHat (aStar q.1)| := abs_sub _ _
    _ ≤ (|banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 q.2| +
          |banditIweSignal u (ε₀ / (k : ℝ) ^ ℓ_ε) (x k ω) (a k ω) q.1 (aStar q.1)|) +
        (|payoffVector u q.1 xHat q.2| + |payoffVector u q.1 xHat (aStar q.1)|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ ((B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε + (B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε) +
        ((B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε + (B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε) :=
        add_le_add (add_le_add (hiwe q.2) (hiwe (aStar q.1)))
          (add_le_add (hpay q.2) (hpay (aStar q.1)))
    _ = (4 * B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε := by ring

private lemma condExp_banditNoiseInc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {ε₀ ℓ_ε γ B_u : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    (hB_pos : 0 < B_u) (hB_le : ∀ i b, |u i b| ≤ B_u)
    {y₀ : ∀ i, A i → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {y p : ℕ → Ω → ∀ i, A i → ℝ} {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    {a : ℕ → Ω → ∀ i, A i}
    (hBandit : IsBanditFtxl u K γ (fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε) y₀ μ ℱ y p x a)
    (aStar : ∀ i, A i) (q : Σ i, A i) {k : ℕ} (hk : 1 ≤ k) :
    μ[banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q k | ℱ k] =ᵐ[μ] 0 := by
  obtain ⟨-, hy_meas, ha_meas, -, hrec⟩ := (isBanditFtxl_iff _ _ _ _ _ _ _ _ _ _ _).mp hBandit
  have hx_eq : ∀ ω, x k ω = mirrorProfile K (y k ω) := fun ω ↦
    ((isDiscreteFtxlRec_iff _ _ _ _ _ _).mp (hrec ω)).2.2.2 k hk
  have hεk := eps_sched_bounds hε₀0 hε₀1 hℓ0 hk
  let εk : ℝ := ε₀ / (k : ℝ) ^ ℓ_ε
  let xHat : Ω → ∀ j, Convexity.StdSimplex ℝ (A j) := fun ω j ↦
    banditMixSimplex hεk.1 hεk.2 (x k ω j)
  have hfun : banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q k =
      (fun ω ↦ banditIweSignal u εk (x k ω) (a k ω) q.1 q.2 -
        banditIweSignal u εk (x k ω) (a k ω) q.1 (aStar q.1)) -
      (fun ω ↦ payoffVector u q.1 (xHat ω) q.2 -
        payoffVector u q.1 (xHat ω) (aStar q.1)) :=
    funext fun ω ↦ banditNoiseInc_eq u hε₀0 hε₀1 hℓ0 x a aStar q hk ω
  have hiwe_int : ∀ α : A q.1,
      Integrable (fun ω ↦ banditIweSignal u εk (x k ω) (a k ω) q.1 α) μ := fun α ↦ by
    have hsm := (stronglyMeasurable_banditIweSignal_step u K εk (hy_meas k hk)
      hx_eq (ha_meas k hk) q.1 α).mono (ℱ.le (k + 1))
    refine (integrable_const (B_u * (Fintype.card (A q.1) : ℝ) / εk)).mono'
      hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_banditIweSignal_le u hεk.1 hεk.2 (x k ω) (a k ω) q.1 α hB_pos.le
      (hB_le q.1 (a k ω))
  have hpay_meas : ∀ α : A q.1,
      StronglyMeasurable[ℱ k] (fun ω ↦ payoffVector u q.1 (xHat ω) α) := fun α ↦
    stronglyMeasurable_payoffVector_banditMix u K hεk.1 hεk.2 (hy_meas k hk) hx_eq q.1 α
  have hpay_int : ∀ α : A q.1,
      Integrable (fun ω ↦ payoffVector u q.1 (xHat ω) α) μ := fun α ↦ by
    refine (integrable_const B_u).mono'
      ((hpay_meas α).mono (ℱ.le k)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, payoffVector_apply]
    exact abs_mixedPayoff_le u q.1 _ (hB_le q.1)
  have hiwe_diff : Integrable (fun ω ↦ banditIweSignal u εk (x k ω) (a k ω) q.1 q.2 -
      banditIweSignal u εk (x k ω) (a k ω) q.1 (aStar q.1)) μ :=
    (hiwe_int q.2).sub (hiwe_int (aStar q.1))
  have hpay_diff : Integrable (fun ω ↦ payoffVector u q.1 (xHat ω) q.2 -
      payoffVector u q.1 (xHat ω) (aStar q.1)) μ :=
    (hpay_int q.2).sub (hpay_int (aStar q.1))
  have hce_iwe : μ[fun ω ↦ banditIweSignal u εk (x k ω) (a k ω) q.1 q.2 -
      banditIweSignal u εk (x k ω) (a k ω) q.1 (aStar q.1) | ℱ k] =ᵐ[μ]
      fun ω ↦ payoffVector u q.1 (xHat ω) q.2 - payoffVector u q.1 (xHat ω) (aStar q.1) := by
    change μ[(fun ω ↦ banditIweSignal u εk (x k ω) (a k ω) q.1 q.2) -
        (fun ω ↦ banditIweSignal u εk (x k ω) (a k ω) q.1 (aStar q.1)) | ℱ k] =ᵐ[μ] _
    filter_upwards [condExp_sub (hiwe_int q.2) (hiwe_int (aStar q.1)) (ℱ k),
      condExp_banditIweSignal u K hBandit hk hεk.1 hεk.2 q.1 q.2,
      condExp_banditIweSignal u K hBandit hk hεk.1 hεk.2 q.1 (aStar q.1)] with ω hs h1 h2
    simp only [Pi.sub_apply] at hs
    rw [hs, h1, h2]
  have hce_pay : μ[fun ω ↦ payoffVector u q.1 (xHat ω) q.2 -
      payoffVector u q.1 (xHat ω) (aStar q.1) | ℱ k] =
      fun ω ↦ payoffVector u q.1 (xHat ω) q.2 - payoffVector u q.1 (xHat ω) (aStar q.1) :=
    condExp_of_stronglyMeasurable (ℱ.le k) ((hpay_meas q.2).sub (hpay_meas (aStar q.1))) hpay_diff
  rw [hfun]
  filter_upwards [condExp_sub hiwe_diff hpay_diff (ℱ k), hce_iwe] with ω hs ha
  simp only [Pi.sub_apply, Pi.zero_apply] at hs ⊢
  rw [hs, ha, hce_pay, sub_self]

private lemma integrable_abs_rpow_banditNoiseInc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {ε₀ ℓ_ε γ B_u A_max q_exp : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    (hB_pos : 0 < B_u) (hB_le : ∀ i b, |u i b| ≤ B_u)
    (hA_ge1 : 1 ≤ A_max) (hA_le : ∀ i, (Fintype.card (A i) : ℝ) ≤ A_max) (hq0 : 0 ≤ q_exp)
    {y₀ : ∀ i, A i → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {y p : ℕ → Ω → ∀ i, A i → ℝ} {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    {a : ℕ → Ω → ∀ i, A i}
    (hBandit : IsBanditFtxl u K γ (fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε) y₀ μ ℱ y p x a)
    (aStar : ∀ i, A i) (q_pair : Σ i, A i) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ |banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q_pair k ω| ^ q_exp) μ := by
  have hsm := (continuous_abs.comp_stronglyMeasurable
    ((banditNoiseInc_stronglyMeasurable u K hε₀0 hε₀1 hℓ0 hBandit aStar q_pair hk).mono
      (ℱ.le (k + 1)))).measurable.pow_const q_exp
  refine (integrable_const (((4 * B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε) ^ q_exp)).mono'
    hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q_exp)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (abs_banditNoiseInc_le u hε₀0 hε₀1 hℓ0 hB_pos hB_le hA_ge1 hA_le x a aStar q_pair hk ω) hq0

private lemma integral_abs_rpow_banditNoiseInc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {ε₀ ℓ_ε γ B_u A_max q_exp : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    (hB_pos : 0 < B_u) (hB_le : ∀ i b, |u i b| ≤ B_u)
    (hA_ge1 : 1 ≤ A_max) (hA_le : ∀ i, (Fintype.card (A i) : ℝ) ≤ A_max) (hq0 : 0 ≤ q_exp)
    {y₀ : ∀ i, A i → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {y p : ℕ → Ω → ∀ i, A i → ℝ} {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)}
    {a : ℕ → Ω → ∀ i, A i}
    (hBandit : IsBanditFtxl u K γ (fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε) y₀ μ ℱ y p x a)
    (aStar : ∀ i, A i) (q_pair : Σ i, A i) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, |banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar q_pair k ω| ^ q_exp ∂μ ≤
      ((4 * B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε) ^ q_exp := by
  have hle := integral_mono
    (integrable_abs_rpow_banditNoiseInc u K hε₀0 hε₀1 hℓ0 hB_pos hB_le hA_ge1 hA_le hq0
      hBandit aStar q_pair hk)
    (integrable_const (((4 * B_u * A_max / ε₀) * (k : ℝ) ^ ℓ_ε) ^ q_exp)) fun ω ↦
    Real.rpow_le_rpow (abs_nonneg _)
      (abs_banditNoiseInc_le u hε₀0 hε₀1 hℓ0 hB_pos hB_le hA_ge1 hA_le x a aStar q_pair hk ω) hq0
  simpa [integral_const, probReal_univ] using hle

private lemma bandit_good_event_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    (aStar : ∀ i, A i) (hnt : ∃ i, Nontrivial (A i))
    {ε₀ ℓ_ε δ c B_u A_max σ₀ μ_exp q s_exp S_p K_bdg B_bad α_γ γ₀ γ : ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε)
    (hδ : 0 < δ) (hc0 : 0 < c) (hB_pos : 0 < B_u) (hB_le : ∀ i b, |u i b| ≤ B_u)
    (hA_ge1 : 1 ≤ A_max) (hA_le : ∀ i, (Fintype.card (A i) : ℝ) ≤ A_max)
    (hσ₀ : σ₀ = 4 * B_u * A_max / ε₀) (hμ_lt1 : μ_exp < 1)
    (hq_gt2 : 2 < q) (hs_def : s_exp = q * (μ_exp - ℓ_ε - 1 / 2)) (hs_gt1 : 1 < s_exp)
    (hSp_def : S_p = ∑' n : ℕ, ((n : ℝ) ^ s_exp)⁻¹)
    (hK_def : K_bdg = (MeasureTheory.discreteBdgConst q / (c / 4) ^ q) * σ₀ ^ q)
    (hB_bad_def : B_bad = ((nonEqPairs aStar).card : ℝ) * K_bdg * (S_p + 1))
    (hα_def : α_γ = q * (1 - μ_exp))
    (hγ₀_def : γ₀ = (δ / B_bad) ^ (1 / α_γ))
    (hγ : 0 < γ) (hγ_lt : γ < γ₀)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
    (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
    (y₀ : ∀ i, A i → ℝ)
    (hBandit : IsBanditFtxl u K γ (fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε) y₀ μ ℱ y p x a) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → ∀ i, ∀ β ≠ aStar i,
        |∑ j ∈ Finset.Icc 1 n,
          γ * banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar ⟨i, β⟩ j ω| ≤
          (c / 4) * (γ * (n : ℝ)) ^ μ_exp := by
  have hσ₀_pos : 0 < σ₀ := by rw [hσ₀]; positivity
  have hq0 : 0 ≤ q := by linarith
  have hs_summable : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s_exp)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs_gt1
  have hSp_nn : 0 ≤ S_p := by
    rw [hSp_def]; exact tsum_nonneg fun n ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hK_bdg_pos : 0 < K_bdg := by
    rw [hK_def]
    exact mul_pos (div_pos (MeasureTheory.discreteBdgConst_pos q)
      (Real.rpow_pos_of_pos (by positivity) q)) (Real.rpow_pos_of_pos hσ₀_pos q)
  have hcard_ne_pos : (0 : ℝ) < ((nonEqPairs aStar).card : ℝ) :=
    Nat.cast_pos.mpr (nonEqPairs_nonempty aStar hnt).card_pos
  have hB_bad_pos : 0 < B_bad := by rw [hB_bad_def]; positivity
  have hα_γ_pos : 0 < α_γ := by
    rw [hα_def]; exact mul_pos (by linarith) (sub_pos.mpr hμ_lt1)
  let ξ := banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar
  let Bad : (Σ i, A i) → ℕ → Set Ω := fun q_pair m ↦
    {ω | (c / 4) * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ_exp <
      |∑ j ∈ Finset.Icc 1 (m + 1), γ * ξ q_pair j ω|}
  have hBad_meas : ∀ q_pair : Σ i, A i, ∀ m : ℕ, MeasurableSet (Bad q_pair m) := fun q_pair m ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m + 1), γ * ξ q_pair j ω) :=
      Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 (m + 1)) fun j hj ↦
        ((banditNoiseInc_stronglyMeasurable u K hε₀0 hε₀1 hℓ0 hBandit
          aStar q_pair (Finset.mem_Icc.mp hj).1).mono (ℱ.le (j + 1))).const_mul γ
    exact (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Ioi
  have hBad_prob : ∀ q_pair : Σ i, A i, ∀ m : ℕ,
      μ.real (Bad q_pair m) ≤ K_bdg * γ ^ α_γ * (((m + 1 : ℕ) : ℝ) ^ s_exp)⁻¹ := by
    intro q_pair m
    have hS_eq : ∑ _k ∈ Finset.Icc 1 (m + 1), γ = γ * ((m + 1 : ℕ) : ℝ) := by
      simp [Nat.card_Icc, mul_comm]
    have hS_pos : 0 < ∑ _k ∈ Finset.Icc 1 (m + 1), γ := by rw [hS_eq]; positivity
    have hsub : Bad q_pair m ⊆
        {ω | (c / 4) * (∑ _k ∈ Finset.Icc 1 (m + 1), γ) ^ μ_exp <
          Finset.sup' (Finset.Icc 1 (m + 1))
            (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
            fun k ↦ |∑ j ∈ Finset.Icc 1 k, γ * ξ q_pair j ω|} := fun ω hω ↦ by
      rw [hS_eq]
      exact lt_of_lt_of_le hω (Finset.le_sup'
        (f := fun k ↦ |∑ j ∈ Finset.Icc 1 k, γ * ξ q_pair j ω|)
        (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), le_rfl⟩))
    have hbdg := (measureReal_mono hsub).trans (martingale_maximal_bound_sum (μ := μ) (ℱ := ℱ)
      (γ := fun _ ↦ γ) (σ := fun k ↦ σ₀ * (k : ℝ) ^ ℓ_ε) (ξ := ξ q_pair) (q := q)
      (μ_exp := μ_exp) (c := c / 4) hq_gt2 (by positivity) (m + 1) (Nat.succ_pos m)
      (fun _ _ ↦ hγ.le) hS_pos
      (fun k hk ↦ banditNoiseInc_stronglyMeasurable u K hε₀0 hε₀1 hℓ0 hBandit aStar q_pair hk)
      (fun k hk ↦ condExp_banditNoiseInc u K hε₀0 hε₀1 hℓ0 hB_pos hB_le hBandit aStar q_pair hk)
      (fun k hk ↦ integrable_abs_rpow_banditNoiseInc u K hε₀0 hε₀1 hℓ0 hB_pos hB_le hA_ge1
        hA_le hq0 hBandit aStar q_pair hk)
      (fun k hk ↦ by
        rw [hσ₀]
        exact integral_abs_rpow_banditNoiseInc_le u K hε₀0 hε₀1 hℓ0 hB_pos hB_le hA_ge1 hA_le
          hq0 hBandit aStar q_pair (Finset.mem_Icc.mp hk).1))
    rw [hS_eq] at hbdg
    refine hbdg.trans ?_
    have hrat := rpow_bdg_ratio_bound (μ_exp := μ_exp) hγ hσ₀_pos hℓ0 hq_gt2 (Nat.succ_pos m)
    rw [hS_eq] at hrat
    rw [mul_div_assoc]
    have hconst_nn : 0 ≤ MeasureTheory.discreteBdgConst q / (c / 4) ^ q :=
      div_nonneg (MeasureTheory.discreteBdgConst_pos q).le (Real.rpow_nonneg (by positivity) q)
    refine (mul_le_mul_of_nonneg_left hrat hconst_nn).trans_eq ?_
    rw [hK_def, hα_def, hs_def]
    ring
  let E_bad : Set Ω := ⋃ q_pair ∈ nonEqPairs aStar, ⋃ m : ℕ, Bad q_pair m
  let E : Set Ω := E_badᶜ
  have hE_bad_meas : MeasurableSet E_bad :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun q_pair _ ↦
      MeasurableSet.iUnion fun m ↦ hBad_meas q_pair m
  have hE_prob : 1 - δ ≤ μ.real E := by
    have htsum_tail : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ s_exp)⁻¹ = S_p := by
      have h0 : (((0 : ℕ) : ℝ) ^ s_exp)⁻¹ = 0 := by
        simp [Real.zero_rpow (by linarith : s_exp ≠ 0)]
      have hsplit := hs_summable.tsum_eq_zero_add
      linarith [hSp_def]
    have hdom_sum : Summable (fun m : ℕ ↦ K_bdg * γ ^ α_γ * (((m + 1 : ℕ) : ℝ) ^ s_exp)⁻¹) :=
      ((summable_nat_add_iff 1).mpr hs_summable).mul_left (K_bdg * γ ^ α_γ)
    have hterm_nn : ∀ m : ℕ, 0 ≤ K_bdg * γ ^ α_γ * (((m + 1 : ℕ) : ℝ) ^ s_exp)⁻¹ := fun m ↦
      mul_nonneg (mul_nonneg hK_bdg_pos.le (Real.rpow_nonneg hγ.le _))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hμ_le : μ E_bad ≤
        ENNReal.ofReal (((nonEqPairs aStar).card : ℝ) * K_bdg * S_p * γ ^ α_γ) := by
      calc μ E_bad
          ≤ ∑ q_pair ∈ nonEqPairs aStar, μ (⋃ m : ℕ, Bad q_pair m) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ q_pair ∈ nonEqPairs aStar, ∑' m : ℕ, μ (Bad q_pair m) :=
            Finset.sum_le_sum fun q_pair _ ↦ measure_iUnion_le _
        _ ≤ ∑ _q_pair ∈ nonEqPairs aStar,
              ∑' m : ℕ, ENNReal.ofReal (K_bdg * γ ^ α_γ * (((m + 1 : ℕ) : ℝ) ^ s_exp)⁻¹) := by
            refine Finset.sum_le_sum fun q_pair _ ↦ tsum_le_tsum fun m ↦ ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Bad q_pair m)), ← measureReal_def]
            exact ENNReal.ofReal_le_ofReal (hBad_prob q_pair m)
        _ = ∑ _q_pair ∈ nonEqPairs aStar, ENNReal.ofReal (K_bdg * γ ^ α_γ * S_p) := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hdom_sum, tsum_mul_left, htsum_tail]
        _ = ENNReal.ofReal (((nonEqPairs aStar).card : ℝ) * K_bdg * S_p * γ ^ α_γ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
              mul_nonneg (mul_nonneg hK_bdg_pos.le (Real.rpow_nonneg hγ.le _)) hSp_nn),
              Finset.sum_const, nsmul_eq_mul]
            congr 1; ring
    have hreal : μ.real E_bad ≤ ((nonEqPairs aStar).card : ℝ) * K_bdg * S_p * γ ^ α_γ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK_bdg_pos.le) hSp_nn)
          (Real.rpow_nonneg hγ.le _)))
    have hγ_pow : γ ^ α_γ ≤ δ / B_bad := by
      have hlt := Real.rpow_le_rpow hγ.le hγ_lt.le hα_γ_pos.le
      refine hlt.trans_eq ?_
      rw [hγ₀_def, ← Real.rpow_mul (div_pos hδ hB_bad_pos).le,
        one_div_mul_cancel hα_γ_pos.ne', Real.rpow_one]
    have hE_bad_le : μ.real E_bad ≤ δ := by
      calc μ.real E_bad
          ≤ ((nonEqPairs aStar).card : ℝ) * K_bdg * S_p * γ ^ α_γ := hreal
        _ ≤ B_bad * γ ^ α_γ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hγ.le _)
            rw [hB_bad_def]
            have h1 : 0 ≤ ((nonEqPairs aStar).card : ℝ) * K_bdg := by positivity
            nlinarith
        _ ≤ B_bad * (δ / B_bad) := mul_le_mul_of_nonneg_left hγ_pow hB_bad_pos.le
        _ = δ := mul_div_cancel₀ δ hB_bad_pos.ne'
    rw [show E = E_badᶜ from rfl, probReal_compl_eq_one_sub hE_bad_meas]
    linarith
  refine ⟨E, hE_bad_meas.compl, hE_prob, fun ω hω n hn i β hβ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact not_lt.mp fun hmem ↦
    hω (Set.mem_biUnion ((mem_nonEqPairs_iff aStar _).mpr hβ) (Set.mem_iUnion.mpr ⟨m, hmem⟩))

private lemma bandit_score_induction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    (aStar : ∀ i, A i) {ε₀ ℓ_ε c c' M B_u C_bias μ_exp γ R_γ : ℝ}
    {N₀ : ℕ} {bump : ℕ → ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε) (hℓ1 : ℓ_ε < 1 / 2)
    (hc0 : 0 < c) (hc'_def : c' = (3 / 2 : ℝ) * c)
    (hB_pos : 0 < B_u) (hB_le : ∀ i b, |u i b| ≤ B_u)
    (hC_bias_def : C_bias = 4 * B_u * (Fintype.card ι : ℝ) * ε₀ / (1 - ℓ_ε))
    (hM : ∀ y' : ∀ i, A i → ℝ,
      (∀ i, ∀ β ≠ aStar i, y' i β - y' i (aStar i) < -M) →
      ∀ i, ∀ β ≠ aStar i,
        payoffVector u i (mirrorProfile K y') (aStar i) -
          payoffVector u i (mirrorProfile K y') β > c')
    (hN₀_ge : ∀ n ≥ N₀,
      C_bias * γ * (n : ℝ) ^ (1 - ℓ_ε) + (c / 4) * (γ * (n : ℝ)) ^ μ_exp ≤
        (c / 2) * γ * (n : ℝ))
    (hbump_lt : ∀ n, n < N₀ → bump n =
      γ * (C_bias * γ * (n : ℝ) ^ (1 - ℓ_ε) + (c / 4) * (γ * (n : ℝ)) ^ μ_exp))
    (hbump_ge : ∀ n, ¬ n < N₀ → bump n = 0)
    (hbump_sum_le : ∀ T : ℕ, ∑ k ∈ Finset.Ico 1 T, bump k ≤ R_γ)
    (hγ : 0 < γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {y p : ℕ → Ω → ∀ i, A i → ℝ}
    {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)} {a : ℕ → Ω → ∀ i, A i}
    {y₀ : ∀ i, A i → ℝ}
    (hBandit : IsBanditFtxl u K γ (fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε) y₀ μ ℱ y p x a)
    (hy₀_margin : ∀ i, ∀ β ≠ aStar i, y₀ i β - y₀ i (aStar i) < -(M + R_γ))
    {E : Set Ω}
    (hnoise_on_E : ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → ∀ i, ∀ β ≠ aStar i,
      |∑ j ∈ Finset.Icc 1 n,
        γ * banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar ⟨i, β⟩ j ω| ≤
        (c / 4) * (γ * (n : ℝ)) ^ μ_exp) :
    ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
      (∀ k, 1 ≤ k → k ≤ T → ∀ i, ∀ β ≠ aStar i, y k ω i β - y k ω i (aStar i) < -M) ∧
      (∀ i, ∀ β ≠ aStar i,
        y T ω i β - y T ω i (aStar i) ≤
          (y₀ i β - y₀ i (aStar i)) + (∑ k ∈ Finset.Ico 1 T, bump k) -
            c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2)) := by
  intro ω hω T hT
  obtain ⟨hy1, -, -, -, hrec⟩ := (isBanditFtxl_iff _ _ _ _ _ _ _ _ _ _ _).mp hBandit
  obtain ⟨-, -, hy_rec, hx_eq⟩ := (isDiscreteFtxlRec_iff _ _ _ _ _ _).mp (hrec ω)
  induction T, hT using Nat.le_induction with
  | base =>
    refine ⟨fun k hk1 hk2 i β hβ ↦ ?_, fun i β _ ↦ ?_⟩
    · have hk : k = 1 := le_antisymm hk2 hk1
      have hR : 0 ≤ R_γ := by simpa using hbump_sum_le 0
      subst hk; rw [hy1 ω]
      linarith [hy₀_margin i β hβ, hR]
    · rw [hy1 ω]; simp
  | succ T hT ih =>
    have hstep : ∀ i, ∀ β ≠ aStar i,
        y (T + 1) ω i β - y (T + 1) ω i (aStar i) ≤
          (y₀ i β - y₀ i (aStar i)) + (∑ k ∈ Finset.Ico 1 (T + 1), bump k) -
            c * γ ^ 2 * (((T + 1 : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) - 1) / 2) := by
      intro i β hβ
      have hp_eq := momentum_diff_eq_sum_signal (hrec ω) i (aStar i) β T
      have hdecomp_sig : ∀ j (hj : j ∈ Finset.Icc 1 T),
          banditIweSignal u (ε₀ / (j : ℝ) ^ ℓ_ε) (x j ω) (a j ω) i β -
            banditIweSignal u (ε₀ / (j : ℝ) ^ ℓ_ε) (x j ω) (a j ω) i (aStar i) =
          (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i)) +
          ((payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) β -
              payoffVector u i (x j ω) β) -
            (payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) (aStar i) -
              payoffVector u i (x j ω) (aStar i))) +
          banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar ⟨i, β⟩ j ω := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [banditNoiseInc_eq u hε₀0 hε₀1 hℓ0 x a aStar ⟨i, β⟩ hj1 ω,
          ← banditMixProfile_eq hε₀0 hε₀1 hℓ0 hj1 (x j ω)]
        ring
      have hsum_split :
          γ * ∑ j ∈ Finset.Icc 1 T,
            (banditIweSignal u (ε₀ / (j : ℝ) ^ ℓ_ε) (x j ω) (a j ω) i β -
              banditIweSignal u (ε₀ / (j : ℝ) ^ ℓ_ε) (x j ω) (a j ω) i (aStar i)) =
          (γ * ∑ j ∈ Finset.Icc 1 T,
            (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i))) +
          (γ * ∑ j ∈ Finset.Icc 1 T,
            ((payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) β -
                payoffVector u i (x j ω) β) -
              (payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) (aStar i) -
                payoffVector u i (x j ω) (aStar i)))) +
          ∑ j ∈ Finset.Icc 1 T, γ * banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar ⟨i, β⟩ j ω := by
        rw [← Finset.mul_sum, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ hdecomp_sig j hj
      have hdrift : γ * ∑ j ∈ Finset.Icc 1 T,
          (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i)) ≤
          -c' * γ * (T : ℝ) := by
        have hsum_d : ∑ j ∈ Finset.Icc 1 T,
            (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i)) ≤
            -(c' * (T : ℝ)) := by
          calc ∑ j ∈ Finset.Icc 1 T,
                (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i))
              ≤ ∑ _j ∈ Finset.Icc 1 T, (-c') := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjm := Finset.mem_Icc.mp hj
                have hdom := hM (y j ω)
                  (fun r α hα ↦ by linarith [ih.1 j hjm.1 hjm.2 r α hα]) i β hβ
                rw [hx_eq j hjm.1]
                linarith
            _ = -(c' * (T : ℝ)) := by simp [Nat.card_Icc]; ring
        nlinarith [mul_le_mul_of_nonneg_left hsum_d hγ.le]
      have hbias : γ * ∑ j ∈ Finset.Icc 1 T,
          ((payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) β -
              payoffVector u i (x j ω) β) -
            (payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) (aStar i) -
              payoffVector u i (x j ω) (aStar i))) ≤
          C_bias * γ * (T : ℝ) ^ (1 - ℓ_ε) := by
        have hterm : ∀ j ∈ Finset.Icc 1 T,
            (payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) β -
                payoffVector u i (x j ω) β) -
              (payoffVector u i (banditMixProfile hε₀0 hε₀1 hℓ0 j (x j ω)) (aStar i) -
                payoffVector u i (x j ω) (aStar i)) ≤
              (4 * B_u * (Fintype.card ι : ℝ) * ε₀) * (j : ℝ) ^ (-ℓ_ε) := fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hεk := eps_sched_bounds hε₀0 hε₀1 hℓ0 hj1
          rw [banditMixProfile_eq hε₀0 hε₀1 hℓ0 hj1 (x j ω)]
          have hb1 := abs_payoffVector_banditMix_sub_le u hεk.1 hεk.2 (x j ω) i β hB_pos.le
            (hB_le i)
          have hb2 := abs_payoffVector_banditMix_sub_le u hεk.1 hεk.2 (x j ω) i (aStar i)
            hB_pos.le (hB_le i)
          have heq1 : 2 * B_u * (Fintype.card ι : ℝ) * (ε₀ / (j : ℝ) ^ ℓ_ε) =
              2 * B_u * (Fintype.card ι : ℝ) * ε₀ * (j : ℝ) ^ (-ℓ_ε) := by
            rw [Real.rpow_neg (Nat.cast_nonneg j), div_eq_mul_inv]; ring
          linarith [(le_abs_self _).trans (hb1.trans_eq heq1),
            (neg_le_abs _).trans (hb2.trans_eq heq1)]
        have hsum_b : ∑ j ∈ Finset.Icc 1 T,
            (4 * B_u * (Fintype.card ι : ℝ) * ε₀) * (j : ℝ) ^ (-ℓ_ε) ≤
            C_bias * (T : ℝ) ^ (1 - ℓ_ε) := by
          rw [← Finset.mul_sum]
          have hmul := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hℓ0 (by linarith) T)
            (by positivity : 0 ≤ 4 * B_u * (Fintype.card ι : ℝ) * ε₀)
          refine hmul.trans_eq ?_
          rw [hC_bias_def]; ring
        have hmul := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans hsum_b) hγ.le
        linarith
      have hnoise : ∑ j ∈ Finset.Icc 1 T,
          γ * banditNoiseInc u hε₀0 hε₀1 hℓ0 x a aStar ⟨i, β⟩ j ω ≤
          (c / 4) * (γ * (T : ℝ)) ^ μ_exp :=
        (le_abs_self _).trans (hnoise_on_E ω hω T hT i β hβ)
      have hp_bound : p (T + 1) ω i β - p (T + 1) ω i (aStar i) ≤
          -c' * γ * (T : ℝ) + C_bias * γ * (T : ℝ) ^ (1 - ℓ_ε) +
            (c / 4) * (γ * (T : ℝ)) ^ μ_exp := by
        rw [hp_eq, hsum_split]; linarith
      have hγp_bound : γ * (p (T + 1) ω i β - p (T + 1) ω i (aStar i)) ≤
          -c * γ ^ 2 * (T : ℝ) + bump T := by
        have hmul := mul_le_mul_of_nonneg_left hp_bound hγ.le
        rw [hc'_def] at hmul
        have hexp : γ * (-((3 / 2 : ℝ) * c) * γ * (T : ℝ) +
            C_bias * γ * (T : ℝ) ^ (1 - ℓ_ε) + (c / 4) * (γ * (T : ℝ)) ^ μ_exp) =
            -(3 / 2 : ℝ) * (c * γ ^ 2 * (T : ℝ)) +
            γ * (C_bias * γ * (T : ℝ) ^ (1 - ℓ_ε) + (c / 4) * (γ * (T : ℝ)) ^ μ_exp) := by
          ring
        by_cases hTN : T < N₀
        · rw [hbump_lt T hTN]
          have hnn : 0 ≤ c * γ ^ 2 * (T : ℝ) := by positivity
          linarith
        · rw [hbump_ge T hTN, add_zero]
          have hmul2 := mul_le_mul_of_nonneg_left (hN₀_ge T (not_lt.mp hTN)) hγ.le
          have hexp2 : γ * ((c / 2) * γ * (T : ℝ)) = (1 / 2 : ℝ) * (c * γ ^ 2 * (T : ℝ)) := by
            ring
          linarith
      have hy_step : y (T + 1) ω i β - y (T + 1) ω i (aStar i) =
          (y T ω i β - y T ω i (aStar i)) +
            γ * (p (T + 1) ω i β - p (T + 1) ω i (aStar i)) := by
        have h := hy_rec T hT
        have hβ' := congrArg (fun f ↦ f i β) h
        have hα' := congrArg (fun f ↦ f i (aStar i)) h
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hβ' hα'
        linarith
      have hIco : ∑ k ∈ Finset.Ico 1 (T + 1), bump k =
          (∑ k ∈ Finset.Ico 1 T, bump k) + bump T :=
        Finset.sum_Ico_succ_top hT bump
      have halg : c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) + c * γ ^ 2 * (T : ℝ) =
          c * γ ^ 2 * (((T + 1 : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) - 1) / 2) := by
        push_cast; ring
      linarith [ih.2 i β hβ]
    refine ⟨fun k hk1 hk2 i β hβ ↦ ?_, hstep⟩
    rcases lt_or_eq_of_le hk2 with hlt | rfl
    · exact ih.1 k hk1 (Nat.lt_succ_iff.mp hlt) i β hβ
    · have hquad_nn : 0 ≤ c * γ ^ 2 * (((T + 1 : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) - 1) / 2) := by
        have h1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 T
        have hsub : 0 ≤ ((T + 1 : ℕ) : ℝ) - 1 := sub_nonneg.mpr h1
        positivity
      linarith [hstep i β hβ, hbump_sum_le (T + 1), hy₀_margin i β hβ]

/-- Local high-probability convergence of bandit-feedback discrete-time `(FTXL)` around a pure
strict Nash equilibrium (`thm:FTXL-bandit`): for exploration schedule
`ε n = ε₀ / n ^ ℓ_ε` with `0 < ε₀ ≤ 1` and `0 < ℓ_ε < 1 / 2`, and failure tolerance `δ > 0`,
there exists `γ₀ > 0` such that for every `0 < γ < γ₀`, there is a neighborhood `U` of the pure
equilibrium profile such that any `IsBanditFtxl` trajectory initialized with
`mirrorProfile K y₀ ∈ U` converges to equilibrium on a measurable event `E` of probability at
least `1 - δ`, and under the negentropy / logit kernel satisfies the superlinear rate
`exp (C - eqDrift u aStar * γ ^ 2 * (T * (T - 1) / 2) + (5 / 9) * eqDrift u aStar *
γ ^ (9 / 5) * T ^ (9 / 5))` for all `ω ∈ E` and `T ≥ 1`. -/
theorem thm_FTXL_bandit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {ε₀ ℓ_ε : ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε) (hℓ1 : ℓ_ε < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let ε : ℕ → ℝ := fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε
    ∃ γ₀ > 0, ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
      ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
          (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
          (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
          (y₀ : ∀ i, A i → ℝ),
          IsBanditFtxl u K γ ε y₀ μ ℱ y p x a →
          mirrorProfile K y₀ ∈ U →
          ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
            E ⊆ {ω | Tendsto (fun n ↦ x n ω) atTop
              (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)))} ∧
            ((∀ i, K i = negEntropyKernel) →
              ∃ C > 0, ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
                profileDist (x T ω) (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
                  Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
                    (5 / 9 : ℝ) * eqDrift u aStar * γ ^ ((9 : ℝ) / 5) *
                      (T : ℝ) ^ ((9 : ℝ) / 5))) := by
  let xStar : ∀ i, Convexity.StdSimplex ℝ (A i) := fun i ↦ Convexity.StdSimplex.single (aStar i)
  set c : ℝ := eqDrift u aStar
  have hc0 : 0 < c := eqDrift_pos hStrict hnt
  let c' : ℝ := (3 / 2 : ℝ) * c
  have hc'_lt : c' < eqGap u aStar := by
    dsimp only [c', c]; rw [eqDrift_def]; linarith [eqGap_pos hStrict hnt]
  obtain ⟨M, -, hM_pos⟩ := score_dom_of_strictNE u K hnt hc'_lt
  have hM : ∀ y' : ∀ i, A i → ℝ,
      (∀ i, ∀ β ≠ aStar i, y' i β - y' i (aStar i) < -M) →
      ∀ i, ∀ β ≠ aStar i,
        payoffVector u i (mirrorProfile K y') (aStar i) -
          payoffVector u i (mirrorProfile K y') β > c' := fun y' hy' i β hβ ↦
    hM_pos y' (fun r α hα ↦ by linarith [hy' r α hα]) i β hβ
  let B_u : ℝ := (∑ i : ι, ∑ b : ∀ j, A j, |u i b|) + 1
  have hB_pos : 0 < B_u := by
    have hnn : 0 ≤ ∑ i : ι, ∑ b : ∀ j, A j, |u i b| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [B_u]; linarith
  have hB_le : ∀ i b, |u i b| ≤ B_u := fun i b ↦ by
    have h1 : |u i b| ≤ ∑ b' : ∀ j, A j, |u i b'| :=
      Finset.single_le_sum (f := fun b' : ∀ j, A j ↦ |u i b'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b' : ∀ j, A j, |u i b'|) ≤ ∑ j : ι, ∑ b' : ∀ k, A k, |u j b'| :=
      Finset.single_le_sum (f := fun j : ι ↦ ∑ b' : ∀ k, A k, |u j b'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [B_u]; linarith
  let A_max : ℝ := (∑ i : ι, (Fintype.card (A i) : ℝ)) + 1
  have hA_ge1 : 1 ≤ A_max := by
    have hnn : 0 ≤ ∑ i : ι, (Fintype.card (A i) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    dsimp only [A_max]; linarith
  have hA_le : ∀ i, (Fintype.card (A i) : ℝ) ≤ A_max := fun i ↦ by
    have h1 := Finset.single_le_sum (f := fun j : ι ↦ (Fintype.card (A j) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    dsimp only [A_max]; linarith
  let σ₀ : ℝ := 4 * B_u * A_max / ε₀
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  let μ_exp : ℝ := (ℓ_ε + 3 / 2) / 2
  have hμ_lt1 : μ_exp < 1 := by dsimp only [μ_exp]; linarith
  have hgap_pos : 0 < μ_exp - ℓ_ε - 1 / 2 := by dsimp only [μ_exp]; linarith
  let q : ℝ := max 3 (2 / (μ_exp - ℓ_ε - 1 / 2))
  have hq_gt2 : 2 < q := by linarith [le_max_left (3 : ℝ) (2 / (μ_exp - ℓ_ε - 1 / 2))]
  let s_exp : ℝ := q * (μ_exp - ℓ_ε - 1 / 2)
  have hs_gt1 : 1 < s_exp := by
    have hq_ge : 2 / (μ_exp - ℓ_ε - 1 / 2) ≤ q :=
      le_max_right (3 : ℝ) (2 / (μ_exp - ℓ_ε - 1 / 2))
    have hmul := mul_le_mul_of_nonneg_right hq_ge hgap_pos.le
    rw [div_mul_cancel₀ _ hgap_pos.ne'] at hmul
    dsimp only [s_exp]; linarith
  let S_p : ℝ := ∑' n : ℕ, ((n : ℝ) ^ s_exp)⁻¹
  have hSp_nn : 0 ≤ S_p :=
    tsum_nonneg fun n ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let K_bdg : ℝ := (MeasureTheory.discreteBdgConst q / (c / 4) ^ q) * σ₀ ^ q
  have hK_bdg_pos : 0 < K_bdg := mul_pos
    (div_pos (MeasureTheory.discreteBdgConst_pos q) (Real.rpow_pos_of_pos (by positivity) q))
    (Real.rpow_pos_of_pos hσ₀_pos q)
  let B_bad : ℝ := ((nonEqPairs aStar).card : ℝ) * K_bdg * (S_p + 1)
  have hB_bad_pos : 0 < B_bad := by
    have hcard : (0 : ℝ) < ((nonEqPairs aStar).card : ℝ) :=
      Nat.cast_pos.mpr (nonEqPairs_nonempty aStar hnt).card_pos
    dsimp only [B_bad]; positivity
  let α_γ : ℝ := q * (1 - μ_exp)
  let γ₀ : ℝ := (δ / B_bad) ^ (1 / α_γ)
  have hγ₀_pos : 0 < γ₀ := Real.rpow_pos_of_pos (div_pos hδ hB_bad_pos) _
  refine ⟨γ₀, hγ₀_pos, fun {γ} hγ hγ_lt ↦ ?_⟩
  let C_bias : ℝ := 4 * B_u * (Fintype.card ι : ℝ) * ε₀ / (1 - ℓ_ε)
  have hC_bias_nn : 0 ≤ C_bias := by
    have h1m : 0 < 1 - ℓ_ε := by linarith
    dsimp only [C_bias]; positivity
  let N₁ : ℕ := max 1 ⌈(4 * C_bias / c) ^ (1 / ℓ_ε)⌉₊
  let N₂ : ℕ := max 1 ⌈1 / γ⌉₊
  let N₀ : ℕ := max N₁ N₂
  let errStep : ℕ → ℝ := fun n ↦
    γ * (C_bias * γ * (n : ℝ) ^ (1 - ℓ_ε) + (c / 4) * (γ * (n : ℝ)) ^ μ_exp)
  let bump : ℕ → ℝ := fun n ↦ if n < N₀ then errStep n else 0
  let R_γ : ℝ := ∑ k ∈ Finset.Ico 1 N₀, errStep k
  have hN₀_ge : ∀ n ≥ N₀,
      C_bias * γ * (n : ℝ) ^ (1 - ℓ_ε) + (c / 4) * (γ * (n : ℝ)) ^ μ_exp ≤
        (c / 2) * γ * (n : ℝ) := fun n hn ↦ by
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 _).trans hn1)
    have hpow_le : (4 * C_bias / c) ^ (1 / ℓ_ε) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn1))
    have hCb_le : 4 * C_bias / c ≤ (n : ℝ) ^ ℓ_ε := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le hℓ0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hℓ0.ne', Real.rpow_one] at h
    have hCb_mul : C_bias ≤ (c / 4) * (n : ℝ) ^ ℓ_ε := by
      have h := mul_le_mul_of_nonneg_left hCb_le (by positivity : 0 ≤ c / 4)
      have hlhs : (c / 4) * (4 * C_bias / c) = C_bias := by
        rw [div_mul_div_comm, show c * (4 * C_bias) = C_bias * (4 * c) by ring,
          mul_div_cancel_right₀ _ (by positivity)]
      linarith
    have hbias_term : C_bias * γ * (n : ℝ) ^ (1 - ℓ_ε) ≤ (c / 4) * γ * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hCb_mul
        (mul_nonneg hγ.le (Real.rpow_nonneg hn_pos.le (1 - ℓ_ε)))
      have hpow_id : (n : ℝ) ^ ℓ_ε * (n : ℝ) ^ (1 - ℓ_ε) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
      calc C_bias * γ * (n : ℝ) ^ (1 - ℓ_ε)
          = C_bias * (γ * (n : ℝ) ^ (1 - ℓ_ε)) := mul_assoc _ _ _
        _ ≤ (c / 4) * (n : ℝ) ^ ℓ_ε * (γ * (n : ℝ) ^ (1 - ℓ_ε)) := hmul
        _ = (c / 4) * γ * ((n : ℝ) ^ ℓ_ε * (n : ℝ) ^ (1 - ℓ_ε)) := by ring
        _ = (c / 4) * γ * (n : ℝ) := by rw [hpow_id]
    have hγn_ge : 1 ≤ γ * (n : ℝ) := by
      have hdiv : 1 / γ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn2))
      simpa only [mul_comm] using (div_le_iff₀ hγ).mp hdiv
    have hnoise_pow : (γ * (n : ℝ)) ^ μ_exp ≤ γ * (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hγn_ge hμ_lt1.le
    have hnoise_term : (c / 4) * (γ * (n : ℝ)) ^ μ_exp ≤ (c / 4) * γ * (n : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hnoise_pow (by positivity : 0 ≤ c / 4)]
    linarith
  have hbump_sum_le : ∀ T : ℕ, ∑ k ∈ Finset.Ico 1 T, bump k ≤ R_γ := fun T ↦ by
    have hsub : ∀ k ∈ Finset.Ico 1 T,
        bump k = if k ∈ Finset.Ico 1 N₀ then errStep k else 0 := fun k hk ↦ by
      simp only [bump, Finset.mem_Ico, (Finset.mem_Ico.mp hk).1, true_and]
    rw [Finset.sum_congr rfl hsub, Finset.sum_ite_mem (Finset.Ico 1 T) (Finset.Ico 1 N₀) errStep]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun k _ _ ↦ by dsimp only [errStep]; positivity
  obtain ⟨δ_U, hδU_pos, hδU⟩ := exists_delta_score_diff_lt K aStar (M + R_γ)
  let U : Set (∀ i, Convexity.StdSimplex ℝ (A i)) := {z | profileDist z xStar < δ_U}
  refine ⟨U, profileDist_lt_mem_nhds xStar hδU_pos,
    fun {Ω} {mΩ} μ _ ℱ y p x a y₀ hBandit hy₀U ↦ ?_⟩
  obtain ⟨E, hE_meas, hE_prob, hnoise_on_E⟩ := bandit_good_event_prob u K aStar hnt hε₀0 hε₀1
    hℓ0 hδ hc0 hB_pos hB_le hA_ge1 hA_le rfl hμ_lt1 hq_gt2 rfl hs_gt1 rfl rfl rfl rfl rfl
    hγ hγ_lt μ ℱ y p x a y₀ hBandit
  have hscore_on_E := bandit_score_induction u K aStar hε₀0 hε₀1 hℓ0 hℓ1 hc0 rfl hB_pos hB_le
    rfl hM hN₀_ge (fun _ h ↦ by simp [bump, h, errStep, C_bias])
    (fun _ h ↦ by simp [bump, h]) hbump_sum_le hγ hBandit (hδU y₀ hy₀U) hnoise_on_E
  obtain ⟨-, -, -, -, hrec⟩ := (isBanditFtxl_iff _ _ _ _ _ _ _ _ _ _ _).mp hBandit
  refine ⟨E, hE_meas, hE_prob, ?_, ?_⟩
  · intro ω hω
    have hmir : Tendsto (fun n ↦ mirrorProfile K (y n ω)) atTop (𝓝 xStar) := by
      refine tendsto_mirrorProfile_pure K (fun n ↦ y n ω) aStar fun i β hβ ↦ ?_
      have hbot : Tendsto (fun T : ℕ ↦
          (y₀ i β - y₀ i (aStar i)) + R_γ -
            c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2)) atTop atBot := by
        refine tendsto_atBot.mpr fun B ↦ ?_
        have hpos : 0 < c * γ ^ 2 / 2 := by positivity
        obtain ⟨N, hN⟩ := exists_nat_ge
          (max (2 : ℝ) ((y₀ i β - y₀ i (aStar i) + R_γ - B) / (c * γ ^ 2 / 2)))
        refine eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
        have hT_ge : max (2 : ℝ) ((y₀ i β - y₀ i (aStar i) + R_γ - B) / (c * γ ^ 2 / 2)) ≤
            (T : ℝ) := hN.trans (Nat.cast_le.mpr hT)
        have hT2 : (2 : ℝ) ≤ (T : ℝ) := (le_max_left _ _).trans hT_ge
        have hTB : (y₀ i β - y₀ i (aStar i) + R_γ - B) / (c * γ ^ 2 / 2) ≤ (T : ℝ) :=
          (le_max_right _ _).trans hT_ge
        have hT_quad : (T : ℝ) / 2 ≤ (T : ℝ) * ((T : ℝ) - 1) / 2 := by nlinarith
        have hB_le' := (div_le_iff₀ hpos).mp hTB
        nlinarith [mul_le_mul_of_nonneg_left hT_quad (by positivity : 0 ≤ c * γ ^ 2)]
      refine tendsto_atBot_mono' atTop ?_ hbot
      filter_upwards [eventually_ge_atTop 1] with T hT
      have h1 := (hscore_on_E ω hω T hT).2 i β hβ
      have h2 := hbump_sum_le T
      linarith
    refine hmir.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 n hn).symm
  · intro hK
    have hne : (nonEqPairs aStar).Nonempty := nonEqPairs_nonempty aStar hnt
    have hι : (Finset.univ : Finset ι).Nonempty := by
      obtain ⟨i, _⟩ := hnt; exact ⟨i, Finset.mem_univ i⟩
    let S : ℝ := (nonEqPairs aStar).sup' hne fun q ↦ y₀ q.1 q.2 - y₀ q.1 (aStar q.1)
    let cardMax : ℝ := Finset.univ.sup' hι fun i ↦ (Fintype.card (A i) : ℝ)
    have hcardMax_pos : 0 < cardMax := by
      obtain ⟨i, _⟩ := hnt
      exact lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos)
        (Finset.le_sup' (fun j ↦ (Fintype.card (A j) : ℝ)) (Finset.mem_univ i))
    let C : ℝ := max 1 (S + R_γ + Real.log cardMax)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ω hω T hT ↦ ?_⟩
    set D : ℝ := c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) -
      (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * (T : ℝ) ^ ((9 : ℝ) / 5)
    have hCD : C - D = C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
        (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * (T : ℝ) ^ ((9 : ℝ) / 5) := by
      dsimp only [D]; ring
    rw [← hCD, profileDist_pure_le_iff (x T ω) aStar (Real.exp_pos _).le]
    intro i
    have hxi : x T ω i = logitSimplex (y T ω i) := by
      have hx := ((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 T hT
      rw [hx, mirrorProfile_apply, hK i, mirrorSimplex_negEntropyKernel_eq_logitSimplex]
    rw [hxi]
    refine (one_sub_weights_logitSimplex_le (y T ω i) (aStar i)).trans ?_
    have hsub_nn : 0 ≤ (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * (T : ℝ) ^ ((9 : ℝ) / 5) := by
      positivity
    have hterm : ∀ β ∈ Finset.univ.filter (· ≠ aStar i),
        Real.exp (y T ω i β - y T ω i (aStar i)) ≤ Real.exp (S + R_γ - D) := fun β hβ ↦ by
      have hβne : β ≠ aStar i := (Finset.mem_filter.mp hβ).2
      have hq : (⟨i, β⟩ : Σ j, A j) ∈ nonEqPairs aStar := (mem_nonEqPairs_iff aStar _).mpr hβne
      have hy0_le : y₀ i β - y₀ i (aStar i) ≤ S :=
        Finset.le_sup' (f := fun q : Σ j, A j ↦ y₀ q.1 q.2 - y₀ q.1 (aStar q.1)) hq
      have hsc := (hscore_on_E ω hω T hT).2 i β hβne
      have hbp := hbump_sum_le T
      exact Real.exp_le_exp.mpr (by dsimp only [D]; linarith)
    calc ∑ β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (y T ω i β - y T ω i (aStar i))
        ≤ ∑ _β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (S + R_γ - D) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (· ≠ aStar i)).card : ℝ) * Real.exp (S + R_γ - D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ cardMax * Real.exp (S + R_γ - D) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans
            (Finset.le_sup' (fun j ↦ (Fintype.card (A j) : ℝ)) (Finset.mem_univ i))
      _ = Real.exp (S + R_γ + Real.log cardMax - D) := by
          rw [show S + R_γ + Real.log cardMax - D = Real.log cardMax + (S + R_γ - D) by ring,
            Real.exp_add, Real.exp_log hcardMax_pos]
      _ ≤ Real.exp (C - D) :=
          Real.exp_le_exp.mpr (by linarith [le_max_right 1 (S + R_γ + Real.log cardMax)])

/-- General strict-equilibrium wrapper for `thm_FTXL_bandit` parameterized by an arbitrary mixed
strategy profile `xStar`, extracting its unique pure action profile `aStar`. -/
theorem thm_FTXL_bandit_of_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {xStar : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hStrict : IsStrictMixedNashEquilibrium u xStar)
    (hnt : ∃ i, Nontrivial (A i)) {ε₀ ℓ_ε : ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε) (hℓ1 : ℓ_ε < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let ε : ℕ → ℝ := fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε
    ∃ aStar : ∀ i, A i,
      xStar = (fun i ↦ Convexity.StdSimplex.single (aStar i)) ∧
      ∃ γ₀ > 0, ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
        ∃ U ∈ 𝓝 xStar,
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
            (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
            (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
            (y₀ : ∀ i, A i → ℝ),
            IsBanditFtxl u K γ ε y₀ μ ℱ y p x a →
            mirrorProfile K y₀ ∈ U →
            ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
              E ⊆ {ω | Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar)} ∧
              ((∀ i, K i = negEntropyKernel) →
                ∃ C > 0, ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
                  profileDist (x T ω) xStar ≤
                    Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
                      (5 / 9 : ℝ) * eqDrift u aStar * γ ^ ((9 : ℝ) / 5) *
                        (T : ℝ) ^ ((9 : ℝ) / 5))) := by
  obtain ⟨aStar, rfl, -⟩ := hStrict.exists_pure
  exact ⟨aStar, rfl, thm_FTXL_bandit u K hStrict hnt hε₀0 hε₀1 hℓ0 hℓ1 hδ⟩

/-- Logit specialization of `thm_FTXL_bandit`: under bandit-feedback discrete `(FTXL)` with
the negentropy / logit regularizer, trajectories initialized near a strict Nash equilibrium
converge with probability at least `1 - δ` at the superlinear rate
`exp (C - eqDrift u aStar * γ ^ 2 * (T * (T - 1) / 2) +
(5 / 9) * eqDrift u aStar * γ ^ (9 / 5) * T ^ (9 / 5))`. -/
theorem thm_FTXL_bandit_logit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {ε₀ ℓ_ε : ℝ}
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hℓ0 : 0 < ℓ_ε) (hℓ1 : ℓ_ε < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let ε : ℕ → ℝ := fun n ↦ ε₀ / (n : ℝ) ^ ℓ_ε
    ∃ γ₀ > 0, ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
      ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
          (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
          (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
          (y₀ : ∀ i, A i → ℝ),
          IsBanditFtxl u (fun _ ↦ negEntropyKernel) γ ε y₀ μ ℱ y p x a →
          logitProfile y₀ ∈ U →
          ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
            E ⊆ {ω | Tendsto (fun n ↦ x n ω) atTop
              (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)))} ∧
            ∃ C > 0, ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
              profileDist (x T ω) (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
                Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
                  (5 / 9 : ℝ) * eqDrift u aStar * γ ^ ((9 : ℝ) / 5) *
                    (T : ℝ) ^ ((9 : ℝ) / 5)) := by
  intro ε
  obtain ⟨γ₀, hγ₀, hmain⟩ :=
    thm_FTXL_bandit u (fun _ ↦ negEntropyKernel) hStrict hnt hε₀0 hε₀1 hℓ0 hℓ1 hδ
  refine ⟨γ₀, hγ₀, fun {γ} hγ hγ_lt ↦ ?_⟩
  obtain ⟨U, hU, htraj⟩ := hmain hγ hγ_lt
  refine ⟨U, hU, fun {Ω} {mΩ} μ _ ℱ y p x a y₀ hBandit hy₀ ↦ ?_⟩
  have hy₀' : mirrorProfile (fun _ ↦ negEntropyKernel) y₀ ∈ U := by
    rwa [mirrorProfile_negEntropyKernel_eq_logitProfile]
  obtain ⟨E, hEm, hEp, hEc, hEr⟩ := htraj μ ℱ y p x a y₀ hBandit hy₀'
  exact ⟨E, hEm, hEp, hEc, hEr fun _ ↦ rfl⟩

end BanditConvergence

end

end Papers.arxiv_2412_20365
